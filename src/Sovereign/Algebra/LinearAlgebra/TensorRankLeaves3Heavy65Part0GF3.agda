{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65Part0GF3
-- M55 重条目分册 65 的树的第 0 部分（709 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy65DataGF3; 主模块 TensorRankLeaves3Heavy65GF3 把各部分接回去并给出 V₆₅-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65Part0GF3 where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₀; V₁₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)

open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65DataGF3

--------------------------------------------------------------------------------
-- 树的第 0 部分: 709 片叶子, 11 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (0), 1 片叶子
--   叶 0: 路径 (0, 0, 0), 选格 [0, 1, 2], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ0 : Fin 3 → Fin 1
s₆₅ₗ0 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₆₅k₀t₀ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ fzero) (suc zero)
sub₆₅k₀t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ0 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
       )
    )

-- 子树 1: 路径 (1), 3 片叶子
--   叶 1: 路径 (1, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1 : Fin 3 → Fin 1
s₆₅ₗ1 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 2: 路径 (1, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ2 : Fin 3 → Fin 1
s₆₅ₗ2 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 3: 路径 (1, 1, 1), 选格 [0, 1, 2], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ3 : Fin 3 → Fin 1
s₆₅ₗ3 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

sub₆₅k₀t₁ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc fzero)) (suc (suc zero))
sub₆₅k₀t₁ = upto (s≤s (s≤s (s≤s z≤n)))
    (upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ3 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ2 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 2: 路径 (2), 1 片叶子
--   叶 4: 路径 (2), 选格 [0], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ4 : Fin 1 → Fin 1
s₆₅ₗ4 = (λ { fzero → fzero })

sub₆₅k₀t₂ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc fzero))) (suc (suc (suc zero)))
sub₆₅k₀t₂ = (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ4 (λ { fzero → refl }) ≤-refl)

-- 子树 3: 路径 (3), 1 片叶子
--   叶 5: 路径 (3), 选格 [0], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ5 : Fin 1 → Fin 1
s₆₅ₗ5 = (λ { fzero → fzero })

sub₆₅k₀t₃ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc fzero)))) (suc (suc (suc (suc zero))))
sub₆₅k₀t₃ = (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ5 (λ { fzero → refl }) ≤-refl)

-- 子树 4: 路径 (4), 7 片叶子
--   叶 6: 路径 (4, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ6 : Fin 3 → Fin 1
s₆₅ₗ6 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 7: 路径 (4, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ7 : Fin 3 → Fin 1
s₆₅ₗ7 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 8: 路径 (4, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ8 : Fin 3 → Fin 1
s₆₅ₗ8 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 9: 路径 (4, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ9 : Fin 3 → Fin 1
s₆₅ₗ9 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 10: 路径 (4, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ10 : Fin 1 → Fin 1
s₆₅ₗ10 = (λ { fzero → fzero })

--   叶 11: 路径 (4, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ11 : Fin 1 → Fin 1
s₆₅ₗ11 = (λ { fzero → fzero })

--   叶 12: 路径 (4, 4), 选格 [0, 1], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ12 : Fin 2 → Fin 1
s₆₅ₗ12 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₆₅k₀t₄ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (suc (suc (suc (suc (suc zero)))))
sub₆₅k₀t₄ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ12 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ11 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ10 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ9 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ8 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ7 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ6 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 5: 路径 (5), 14 片叶子
--   叶 13: 路径 (5, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ13 : Fin 3 → Fin 1
s₆₅ₗ13 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 14: 路径 (5, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ14 : Fin 3 → Fin 1
s₆₅ₗ14 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 15: 路径 (5, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ15 : Fin 3 → Fin 1
s₆₅ₗ15 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 16: 路径 (5, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ16 : Fin 3 → Fin 1
s₆₅ₗ16 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 17: 路径 (5, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ17 : Fin 1 → Fin 1
s₆₅ₗ17 = (λ { fzero → fzero })

--   叶 18: 路径 (5, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ18 : Fin 1 → Fin 1
s₆₅ₗ18 = (λ { fzero → fzero })

--   叶 19: 路径 (5, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ19 : Fin 3 → Fin 1
s₆₅ₗ19 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 20: 路径 (5, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ20 : Fin 3 → Fin 1
s₆₅ₗ20 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 21: 路径 (5, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ21 : Fin 3 → Fin 1
s₆₅ₗ21 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 22: 路径 (5, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ22 : Fin 3 → Fin 1
s₆₅ₗ22 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 23: 路径 (5, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ23 : Fin 1 → Fin 1
s₆₅ₗ23 = (λ { fzero → fzero })

--   叶 24: 路径 (5, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ24 : Fin 1 → Fin 1
s₆₅ₗ24 = (λ { fzero → fzero })

--   叶 25: 路径 (5, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ25 : Fin 2 → Fin 1
s₆₅ₗ25 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 26: 路径 (5, 5), 选格 [0, 1], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ26 : Fin 2 → Fin 1
s₆₅ₗ26 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₆₅k₀t₅ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (suc (suc (suc (suc (suc (suc zero))))))
sub₆₅k₀t₅ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ26 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ25 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ24 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ23 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ22 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ21 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ20 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ19 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ18 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ17 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ16 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ15 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ14 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ13 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 6: 路径 (6), 28 片叶子
--   叶 27: 路径 (6, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ27 : Fin 3 → Fin 1
s₆₅ₗ27 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 28: 路径 (6, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ28 : Fin 3 → Fin 1
s₆₅ₗ28 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 29: 路径 (6, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ29 : Fin 3 → Fin 1
s₆₅ₗ29 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 30: 路径 (6, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ30 : Fin 3 → Fin 1
s₆₅ₗ30 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 31: 路径 (6, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ31 : Fin 1 → Fin 1
s₆₅ₗ31 = (λ { fzero → fzero })

--   叶 32: 路径 (6, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ32 : Fin 1 → Fin 1
s₆₅ₗ32 = (λ { fzero → fzero })

--   叶 33: 路径 (6, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ33 : Fin 3 → Fin 1
s₆₅ₗ33 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 34: 路径 (6, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ34 : Fin 3 → Fin 1
s₆₅ₗ34 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 35: 路径 (6, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ35 : Fin 3 → Fin 1
s₆₅ₗ35 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 36: 路径 (6, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ36 : Fin 3 → Fin 1
s₆₅ₗ36 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 37: 路径 (6, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ37 : Fin 1 → Fin 1
s₆₅ₗ37 = (λ { fzero → fzero })

--   叶 38: 路径 (6, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ38 : Fin 1 → Fin 1
s₆₅ₗ38 = (λ { fzero → fzero })

--   叶 39: 路径 (6, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ39 : Fin 2 → Fin 1
s₆₅ₗ39 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 40: 路径 (6, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ40 : Fin 3 → Fin 1
s₆₅ₗ40 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 41: 路径 (6, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ41 : Fin 3 → Fin 1
s₆₅ₗ41 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 42: 路径 (6, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ42 : Fin 3 → Fin 1
s₆₅ₗ42 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 43: 路径 (6, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ43 : Fin 3 → Fin 1
s₆₅ₗ43 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 44: 路径 (6, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ44 : Fin 1 → Fin 1
s₆₅ₗ44 = (λ { fzero → fzero })

--   叶 45: 路径 (6, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ45 : Fin 1 → Fin 1
s₆₅ₗ45 = (λ { fzero → fzero })

--   叶 46: 路径 (6, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ46 : Fin 3 → Fin 1
s₆₅ₗ46 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 47: 路径 (6, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ47 : Fin 3 → Fin 1
s₆₅ₗ47 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 48: 路径 (6, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ48 : Fin 3 → Fin 1
s₆₅ₗ48 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 49: 路径 (6, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ49 : Fin 3 → Fin 1
s₆₅ₗ49 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 50: 路径 (6, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ50 : Fin 1 → Fin 1
s₆₅ₗ50 = (λ { fzero → fzero })

--   叶 51: 路径 (6, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ51 : Fin 1 → Fin 1
s₆₅ₗ51 = (λ { fzero → fzero })

--   叶 52: 路径 (6, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ52 : Fin 2 → Fin 1
s₆₅ₗ52 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 53: 路径 (6, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ53 : Fin 2 → Fin 1
s₆₅ₗ53 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 54: 路径 (6, 6), 选格 [0, 1], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ54 : Fin 2 → Fin 1
s₆₅ₗ54 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₆₅k₀t₆ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (suc (suc (suc (suc (suc (suc (suc zero)))))))
sub₆₅k₀t₆ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ54 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ53 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ52 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ51 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ50 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ49 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ48 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ47 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ46 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ45 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ44 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ43 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ42 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ41 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ40 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ39 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ38 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ37 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ36 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ35 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ34 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ33 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ32 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ31 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ30 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ29 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ28 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ27 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 7: 路径 (7), 56 片叶子
--   叶 55: 路径 (7, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ55 : Fin 3 → Fin 1
s₆₅ₗ55 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 56: 路径 (7, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ56 : Fin 3 → Fin 1
s₆₅ₗ56 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 57: 路径 (7, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ57 : Fin 3 → Fin 1
s₆₅ₗ57 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 58: 路径 (7, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ58 : Fin 3 → Fin 1
s₆₅ₗ58 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 59: 路径 (7, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ59 : Fin 1 → Fin 1
s₆₅ₗ59 = (λ { fzero → fzero })

--   叶 60: 路径 (7, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ60 : Fin 1 → Fin 1
s₆₅ₗ60 = (λ { fzero → fzero })

--   叶 61: 路径 (7, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ61 : Fin 3 → Fin 1
s₆₅ₗ61 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 62: 路径 (7, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ62 : Fin 3 → Fin 1
s₆₅ₗ62 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 63: 路径 (7, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ63 : Fin 3 → Fin 1
s₆₅ₗ63 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 64: 路径 (7, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ64 : Fin 3 → Fin 1
s₆₅ₗ64 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 65: 路径 (7, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ65 : Fin 1 → Fin 1
s₆₅ₗ65 = (λ { fzero → fzero })

--   叶 66: 路径 (7, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ66 : Fin 1 → Fin 1
s₆₅ₗ66 = (λ { fzero → fzero })

--   叶 67: 路径 (7, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ67 : Fin 2 → Fin 1
s₆₅ₗ67 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 68: 路径 (7, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ68 : Fin 3 → Fin 1
s₆₅ₗ68 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 69: 路径 (7, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ69 : Fin 3 → Fin 1
s₆₅ₗ69 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 70: 路径 (7, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ70 : Fin 3 → Fin 1
s₆₅ₗ70 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 71: 路径 (7, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ71 : Fin 3 → Fin 1
s₆₅ₗ71 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 72: 路径 (7, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ72 : Fin 1 → Fin 1
s₆₅ₗ72 = (λ { fzero → fzero })

--   叶 73: 路径 (7, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ73 : Fin 1 → Fin 1
s₆₅ₗ73 = (λ { fzero → fzero })

--   叶 74: 路径 (7, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ74 : Fin 3 → Fin 1
s₆₅ₗ74 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 75: 路径 (7, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ75 : Fin 3 → Fin 1
s₆₅ₗ75 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 76: 路径 (7, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ76 : Fin 3 → Fin 1
s₆₅ₗ76 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 77: 路径 (7, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ77 : Fin 3 → Fin 1
s₆₅ₗ77 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 78: 路径 (7, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ78 : Fin 1 → Fin 1
s₆₅ₗ78 = (λ { fzero → fzero })

--   叶 79: 路径 (7, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ79 : Fin 1 → Fin 1
s₆₅ₗ79 = (λ { fzero → fzero })

--   叶 80: 路径 (7, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ80 : Fin 2 → Fin 1
s₆₅ₗ80 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 81: 路径 (7, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ81 : Fin 2 → Fin 1
s₆₅ₗ81 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 82: 路径 (7, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ82 : Fin 3 → Fin 1
s₆₅ₗ82 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 83: 路径 (7, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ83 : Fin 3 → Fin 1
s₆₅ₗ83 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 84: 路径 (7, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ84 : Fin 3 → Fin 1
s₆₅ₗ84 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 85: 路径 (7, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ85 : Fin 3 → Fin 1
s₆₅ₗ85 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 86: 路径 (7, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ86 : Fin 1 → Fin 1
s₆₅ₗ86 = (λ { fzero → fzero })

--   叶 87: 路径 (7, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ87 : Fin 1 → Fin 1
s₆₅ₗ87 = (λ { fzero → fzero })

--   叶 88: 路径 (7, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ88 : Fin 3 → Fin 1
s₆₅ₗ88 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 89: 路径 (7, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ89 : Fin 3 → Fin 1
s₆₅ₗ89 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 90: 路径 (7, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ90 : Fin 3 → Fin 1
s₆₅ₗ90 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 91: 路径 (7, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ91 : Fin 3 → Fin 1
s₆₅ₗ91 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 92: 路径 (7, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ92 : Fin 1 → Fin 1
s₆₅ₗ92 = (λ { fzero → fzero })

--   叶 93: 路径 (7, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ93 : Fin 1 → Fin 1
s₆₅ₗ93 = (λ { fzero → fzero })

--   叶 94: 路径 (7, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ94 : Fin 2 → Fin 1
s₆₅ₗ94 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 95: 路径 (7, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ95 : Fin 3 → Fin 1
s₆₅ₗ95 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 96: 路径 (7, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ96 : Fin 3 → Fin 1
s₆₅ₗ96 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 97: 路径 (7, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ97 : Fin 3 → Fin 1
s₆₅ₗ97 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 98: 路径 (7, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ98 : Fin 3 → Fin 1
s₆₅ₗ98 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 99: 路径 (7, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ99 : Fin 1 → Fin 1
s₆₅ₗ99 = (λ { fzero → fzero })

--   叶 100: 路径 (7, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ100 : Fin 1 → Fin 1
s₆₅ₗ100 = (λ { fzero → fzero })

--   叶 101: 路径 (7, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ101 : Fin 3 → Fin 1
s₆₅ₗ101 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 102: 路径 (7, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ102 : Fin 3 → Fin 1
s₆₅ₗ102 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 103: 路径 (7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ103 : Fin 3 → Fin 1
s₆₅ₗ103 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 104: 路径 (7, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ104 : Fin 3 → Fin 1
s₆₅ₗ104 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 105: 路径 (7, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ105 : Fin 1 → Fin 1
s₆₅ₗ105 = (λ { fzero → fzero })

--   叶 106: 路径 (7, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ106 : Fin 1 → Fin 1
s₆₅ₗ106 = (λ { fzero → fzero })

--   叶 107: 路径 (7, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ107 : Fin 2 → Fin 1
s₆₅ₗ107 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 108: 路径 (7, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ108 : Fin 2 → Fin 1
s₆₅ₗ108 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 109: 路径 (7, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ109 : Fin 2 → Fin 1
s₆₅ₗ109 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 110: 路径 (7, 7), 选格 [0, 1], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ110 : Fin 2 → Fin 1
s₆₅ₗ110 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₆₅k₀t₇ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))
sub₆₅k₀t₇ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ110 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ109 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ108 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ107 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ106 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ105 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ104 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ103 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ102 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ101 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ100 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ99 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ98 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ97 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ96 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ95 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ94 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ93 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ92 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ91 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ90 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ89 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ88 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ87 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ86 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ85 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ84 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ83 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ82 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ81 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ80 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ79 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ78 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ77 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ76 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ75 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ74 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ73 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ72 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ71 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ70 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ69 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ68 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ67 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ66 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ65 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ64 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ63 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ62 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ61 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ60 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ59 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ58 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ57 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ56 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ55 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 8: 路径 (8), 112 片叶子
--   叶 111: 路径 (8, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ111 : Fin 3 → Fin 1
s₆₅ₗ111 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 112: 路径 (8, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ112 : Fin 3 → Fin 1
s₆₅ₗ112 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 113: 路径 (8, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ113 : Fin 3 → Fin 1
s₆₅ₗ113 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 114: 路径 (8, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ114 : Fin 3 → Fin 1
s₆₅ₗ114 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 115: 路径 (8, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ115 : Fin 1 → Fin 1
s₆₅ₗ115 = (λ { fzero → fzero })

--   叶 116: 路径 (8, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ116 : Fin 1 → Fin 1
s₆₅ₗ116 = (λ { fzero → fzero })

--   叶 117: 路径 (8, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ117 : Fin 3 → Fin 1
s₆₅ₗ117 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 118: 路径 (8, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ118 : Fin 3 → Fin 1
s₆₅ₗ118 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 119: 路径 (8, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ119 : Fin 3 → Fin 1
s₆₅ₗ119 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 120: 路径 (8, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ120 : Fin 3 → Fin 1
s₆₅ₗ120 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 121: 路径 (8, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ121 : Fin 1 → Fin 1
s₆₅ₗ121 = (λ { fzero → fzero })

--   叶 122: 路径 (8, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ122 : Fin 1 → Fin 1
s₆₅ₗ122 = (λ { fzero → fzero })

--   叶 123: 路径 (8, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ123 : Fin 2 → Fin 1
s₆₅ₗ123 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 124: 路径 (8, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ124 : Fin 3 → Fin 1
s₆₅ₗ124 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 125: 路径 (8, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ125 : Fin 3 → Fin 1
s₆₅ₗ125 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 126: 路径 (8, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ126 : Fin 3 → Fin 1
s₆₅ₗ126 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 127: 路径 (8, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ127 : Fin 3 → Fin 1
s₆₅ₗ127 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 128: 路径 (8, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ128 : Fin 1 → Fin 1
s₆₅ₗ128 = (λ { fzero → fzero })

--   叶 129: 路径 (8, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ129 : Fin 1 → Fin 1
s₆₅ₗ129 = (λ { fzero → fzero })

--   叶 130: 路径 (8, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ130 : Fin 3 → Fin 1
s₆₅ₗ130 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 131: 路径 (8, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ131 : Fin 3 → Fin 1
s₆₅ₗ131 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 132: 路径 (8, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ132 : Fin 3 → Fin 1
s₆₅ₗ132 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 133: 路径 (8, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ133 : Fin 3 → Fin 1
s₆₅ₗ133 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 134: 路径 (8, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ134 : Fin 1 → Fin 1
s₆₅ₗ134 = (λ { fzero → fzero })

--   叶 135: 路径 (8, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ135 : Fin 1 → Fin 1
s₆₅ₗ135 = (λ { fzero → fzero })

--   叶 136: 路径 (8, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ136 : Fin 2 → Fin 1
s₆₅ₗ136 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 137: 路径 (8, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ137 : Fin 2 → Fin 1
s₆₅ₗ137 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 138: 路径 (8, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ138 : Fin 3 → Fin 1
s₆₅ₗ138 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 139: 路径 (8, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ139 : Fin 3 → Fin 1
s₆₅ₗ139 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 140: 路径 (8, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ140 : Fin 3 → Fin 1
s₆₅ₗ140 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 141: 路径 (8, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ141 : Fin 3 → Fin 1
s₆₅ₗ141 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 142: 路径 (8, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ142 : Fin 1 → Fin 1
s₆₅ₗ142 = (λ { fzero → fzero })

--   叶 143: 路径 (8, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ143 : Fin 1 → Fin 1
s₆₅ₗ143 = (λ { fzero → fzero })

--   叶 144: 路径 (8, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ144 : Fin 3 → Fin 1
s₆₅ₗ144 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 145: 路径 (8, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ145 : Fin 3 → Fin 1
s₆₅ₗ145 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 146: 路径 (8, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ146 : Fin 3 → Fin 1
s₆₅ₗ146 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 147: 路径 (8, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ147 : Fin 3 → Fin 1
s₆₅ₗ147 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 148: 路径 (8, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ148 : Fin 1 → Fin 1
s₆₅ₗ148 = (λ { fzero → fzero })

--   叶 149: 路径 (8, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ149 : Fin 1 → Fin 1
s₆₅ₗ149 = (λ { fzero → fzero })

--   叶 150: 路径 (8, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ150 : Fin 2 → Fin 1
s₆₅ₗ150 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 151: 路径 (8, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ151 : Fin 3 → Fin 1
s₆₅ₗ151 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 152: 路径 (8, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ152 : Fin 3 → Fin 1
s₆₅ₗ152 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 153: 路径 (8, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ153 : Fin 3 → Fin 1
s₆₅ₗ153 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 154: 路径 (8, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ154 : Fin 3 → Fin 1
s₆₅ₗ154 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 155: 路径 (8, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ155 : Fin 1 → Fin 1
s₆₅ₗ155 = (λ { fzero → fzero })

--   叶 156: 路径 (8, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ156 : Fin 1 → Fin 1
s₆₅ₗ156 = (λ { fzero → fzero })

--   叶 157: 路径 (8, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ157 : Fin 3 → Fin 1
s₆₅ₗ157 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 158: 路径 (8, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ158 : Fin 3 → Fin 1
s₆₅ₗ158 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 159: 路径 (8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ159 : Fin 3 → Fin 1
s₆₅ₗ159 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 160: 路径 (8, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ160 : Fin 3 → Fin 1
s₆₅ₗ160 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 161: 路径 (8, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ161 : Fin 1 → Fin 1
s₆₅ₗ161 = (λ { fzero → fzero })

--   叶 162: 路径 (8, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ162 : Fin 1 → Fin 1
s₆₅ₗ162 = (λ { fzero → fzero })

--   叶 163: 路径 (8, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ163 : Fin 2 → Fin 1
s₆₅ₗ163 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 164: 路径 (8, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ164 : Fin 2 → Fin 1
s₆₅ₗ164 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 165: 路径 (8, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ165 : Fin 2 → Fin 1
s₆₅ₗ165 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 166: 路径 (8, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ166 : Fin 3 → Fin 1
s₆₅ₗ166 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 167: 路径 (8, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ167 : Fin 3 → Fin 1
s₆₅ₗ167 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 168: 路径 (8, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ168 : Fin 3 → Fin 1
s₆₅ₗ168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 169: 路径 (8, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ169 : Fin 3 → Fin 1
s₆₅ₗ169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 170: 路径 (8, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ170 : Fin 1 → Fin 1
s₆₅ₗ170 = (λ { fzero → fzero })

--   叶 171: 路径 (8, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ171 : Fin 1 → Fin 1
s₆₅ₗ171 = (λ { fzero → fzero })

--   叶 172: 路径 (8, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ172 : Fin 3 → Fin 1
s₆₅ₗ172 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 173: 路径 (8, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ173 : Fin 3 → Fin 1
s₆₅ₗ173 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 174: 路径 (8, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ174 : Fin 3 → Fin 1
s₆₅ₗ174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 175: 路径 (8, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ175 : Fin 3 → Fin 1
s₆₅ₗ175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 176: 路径 (8, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ176 : Fin 1 → Fin 1
s₆₅ₗ176 = (λ { fzero → fzero })

--   叶 177: 路径 (8, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ177 : Fin 1 → Fin 1
s₆₅ₗ177 = (λ { fzero → fzero })

--   叶 178: 路径 (8, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ178 : Fin 2 → Fin 1
s₆₅ₗ178 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 179: 路径 (8, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ179 : Fin 3 → Fin 1
s₆₅ₗ179 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 180: 路径 (8, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ180 : Fin 3 → Fin 1
s₆₅ₗ180 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 181: 路径 (8, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ181 : Fin 3 → Fin 1
s₆₅ₗ181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 182: 路径 (8, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ182 : Fin 3 → Fin 1
s₆₅ₗ182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 183: 路径 (8, 7, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ183 : Fin 1 → Fin 1
s₆₅ₗ183 = (λ { fzero → fzero })

--   叶 184: 路径 (8, 7, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ184 : Fin 1 → Fin 1
s₆₅ₗ184 = (λ { fzero → fzero })

--   叶 185: 路径 (8, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ185 : Fin 3 → Fin 1
s₆₅ₗ185 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 186: 路径 (8, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ186 : Fin 3 → Fin 1
s₆₅ₗ186 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 187: 路径 (8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ187 : Fin 3 → Fin 1
s₆₅ₗ187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 188: 路径 (8, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ188 : Fin 3 → Fin 1
s₆₅ₗ188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 189: 路径 (8, 7, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ189 : Fin 1 → Fin 1
s₆₅ₗ189 = (λ { fzero → fzero })

--   叶 190: 路径 (8, 7, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ190 : Fin 1 → Fin 1
s₆₅ₗ190 = (λ { fzero → fzero })

--   叶 191: 路径 (8, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ191 : Fin 2 → Fin 1
s₆₅ₗ191 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 192: 路径 (8, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ192 : Fin 2 → Fin 1
s₆₅ₗ192 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 193: 路径 (8, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ193 : Fin 3 → Fin 1
s₆₅ₗ193 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 194: 路径 (8, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ194 : Fin 3 → Fin 1
s₆₅ₗ194 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 195: 路径 (8, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ195 : Fin 3 → Fin 1
s₆₅ₗ195 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 196: 路径 (8, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ196 : Fin 3 → Fin 1
s₆₅ₗ196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 197: 路径 (8, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ197 : Fin 1 → Fin 1
s₆₅ₗ197 = (λ { fzero → fzero })

--   叶 198: 路径 (8, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ198 : Fin 1 → Fin 1
s₆₅ₗ198 = (λ { fzero → fzero })

--   叶 199: 路径 (8, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ199 : Fin 3 → Fin 1
s₆₅ₗ199 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 200: 路径 (8, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ200 : Fin 3 → Fin 1
s₆₅ₗ200 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 201: 路径 (8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ201 : Fin 3 → Fin 1
s₆₅ₗ201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 202: 路径 (8, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ202 : Fin 3 → Fin 1
s₆₅ₗ202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 203: 路径 (8, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ203 : Fin 1 → Fin 1
s₆₅ₗ203 = (λ { fzero → fzero })

--   叶 204: 路径 (8, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ204 : Fin 1 → Fin 1
s₆₅ₗ204 = (λ { fzero → fzero })

--   叶 205: 路径 (8, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ205 : Fin 2 → Fin 1
s₆₅ₗ205 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 206: 路径 (8, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ206 : Fin 3 → Fin 1
s₆₅ₗ206 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 207: 路径 (8, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ207 : Fin 3 → Fin 1
s₆₅ₗ207 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 208: 路径 (8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ208 : Fin 3 → Fin 1
s₆₅ₗ208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 209: 路径 (8, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ209 : Fin 3 → Fin 1
s₆₅ₗ209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 210: 路径 (8, 7, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ210 : Fin 1 → Fin 1
s₆₅ₗ210 = (λ { fzero → fzero })

--   叶 211: 路径 (8, 7, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ211 : Fin 1 → Fin 1
s₆₅ₗ211 = (λ { fzero → fzero })

--   叶 212: 路径 (8, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ212 : Fin 3 → Fin 1
s₆₅ₗ212 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 213: 路径 (8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ213 : Fin 3 → Fin 1
s₆₅ₗ213 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 214: 路径 (8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ214 : Fin 3 → Fin 1
s₆₅ₗ214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 215: 路径 (8, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ215 : Fin 3 → Fin 1
s₆₅ₗ215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 216: 路径 (8, 7, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ216 : Fin 1 → Fin 1
s₆₅ₗ216 = (λ { fzero → fzero })

--   叶 217: 路径 (8, 7, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ217 : Fin 1 → Fin 1
s₆₅ₗ217 = (λ { fzero → fzero })

--   叶 218: 路径 (8, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ218 : Fin 2 → Fin 1
s₆₅ₗ218 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 219: 路径 (8, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ219 : Fin 2 → Fin 1
s₆₅ₗ219 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 220: 路径 (8, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ220 : Fin 2 → Fin 1
s₆₅ₗ220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 221: 路径 (8, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ221 : Fin 2 → Fin 1
s₆₅ₗ221 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 222: 路径 (8, 8), 选格 [0, 1], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ222 : Fin 2 → Fin 1
s₆₅ₗ222 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₆₅k₀t₈ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))
sub₆₅k₀t₈ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ222 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ221 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ219 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ218 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ217 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ216 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ213 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ212 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ211 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ210 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ207 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ206 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ205 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ204 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ203 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ200 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ199 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ198 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ197 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ195 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ194 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ193 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ192 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ191 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ190 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ189 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ186 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ185 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ184 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ183 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ180 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ179 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ178 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ177 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ176 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ173 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ172 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ171 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ170 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ167 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ166 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ165 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ164 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ163 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ162 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ161 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ160 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ159 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ158 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ157 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ156 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ155 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ154 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ153 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ152 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ151 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ150 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ149 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ148 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ147 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ146 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ145 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ144 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ143 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ142 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ141 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ140 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ139 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ138 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ137 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ136 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ135 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ134 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ133 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ132 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ131 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ130 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ129 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ128 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ127 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ126 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ125 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ124 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ123 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ122 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ121 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ120 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ119 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ118 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ117 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ116 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ115 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ114 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ113 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ112 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ111 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 9: 路径 (9), 224 片叶子
--   叶 223: 路径 (9, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ223 : Fin 3 → Fin 1
s₆₅ₗ223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 224: 路径 (9, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ224 : Fin 3 → Fin 1
s₆₅ₗ224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 225: 路径 (9, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ225 : Fin 3 → Fin 1
s₆₅ₗ225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 226: 路径 (9, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ226 : Fin 3 → Fin 1
s₆₅ₗ226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 227: 路径 (9, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ227 : Fin 1 → Fin 1
s₆₅ₗ227 = (λ { fzero → fzero })

--   叶 228: 路径 (9, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ228 : Fin 1 → Fin 1
s₆₅ₗ228 = (λ { fzero → fzero })

--   叶 229: 路径 (9, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ229 : Fin 3 → Fin 1
s₆₅ₗ229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 230: 路径 (9, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ230 : Fin 3 → Fin 1
s₆₅ₗ230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 231: 路径 (9, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ231 : Fin 3 → Fin 1
s₆₅ₗ231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 232: 路径 (9, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ232 : Fin 3 → Fin 1
s₆₅ₗ232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 233: 路径 (9, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ233 : Fin 1 → Fin 1
s₆₅ₗ233 = (λ { fzero → fzero })

--   叶 234: 路径 (9, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ234 : Fin 1 → Fin 1
s₆₅ₗ234 = (λ { fzero → fzero })

--   叶 235: 路径 (9, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ235 : Fin 2 → Fin 1
s₆₅ₗ235 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 236: 路径 (9, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ236 : Fin 3 → Fin 1
s₆₅ₗ236 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 237: 路径 (9, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ237 : Fin 3 → Fin 1
s₆₅ₗ237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 238: 路径 (9, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ238 : Fin 3 → Fin 1
s₆₅ₗ238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 239: 路径 (9, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ239 : Fin 3 → Fin 1
s₆₅ₗ239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 240: 路径 (9, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ240 : Fin 1 → Fin 1
s₆₅ₗ240 = (λ { fzero → fzero })

--   叶 241: 路径 (9, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ241 : Fin 1 → Fin 1
s₆₅ₗ241 = (λ { fzero → fzero })

--   叶 242: 路径 (9, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ242 : Fin 3 → Fin 1
s₆₅ₗ242 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 243: 路径 (9, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ243 : Fin 3 → Fin 1
s₆₅ₗ243 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 244: 路径 (9, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ244 : Fin 3 → Fin 1
s₆₅ₗ244 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 245: 路径 (9, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ245 : Fin 3 → Fin 1
s₆₅ₗ245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 246: 路径 (9, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ246 : Fin 1 → Fin 1
s₆₅ₗ246 = (λ { fzero → fzero })

--   叶 247: 路径 (9, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ247 : Fin 1 → Fin 1
s₆₅ₗ247 = (λ { fzero → fzero })

--   叶 248: 路径 (9, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ248 : Fin 2 → Fin 1
s₆₅ₗ248 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 249: 路径 (9, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ249 : Fin 2 → Fin 1
s₆₅ₗ249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 250: 路径 (9, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ250 : Fin 3 → Fin 1
s₆₅ₗ250 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 251: 路径 (9, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ251 : Fin 3 → Fin 1
s₆₅ₗ251 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 252: 路径 (9, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ252 : Fin 3 → Fin 1
s₆₅ₗ252 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 253: 路径 (9, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ253 : Fin 3 → Fin 1
s₆₅ₗ253 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 254: 路径 (9, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ254 : Fin 1 → Fin 1
s₆₅ₗ254 = (λ { fzero → fzero })

--   叶 255: 路径 (9, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ255 : Fin 1 → Fin 1
s₆₅ₗ255 = (λ { fzero → fzero })

--   叶 256: 路径 (9, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ256 : Fin 3 → Fin 1
s₆₅ₗ256 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 257: 路径 (9, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ257 : Fin 3 → Fin 1
s₆₅ₗ257 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 258: 路径 (9, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ258 : Fin 3 → Fin 1
s₆₅ₗ258 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 259: 路径 (9, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ259 : Fin 3 → Fin 1
s₆₅ₗ259 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 260: 路径 (9, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ260 : Fin 1 → Fin 1
s₆₅ₗ260 = (λ { fzero → fzero })

--   叶 261: 路径 (9, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ261 : Fin 1 → Fin 1
s₆₅ₗ261 = (λ { fzero → fzero })

--   叶 262: 路径 (9, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ262 : Fin 2 → Fin 1
s₆₅ₗ262 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 263: 路径 (9, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ263 : Fin 3 → Fin 1
s₆₅ₗ263 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 264: 路径 (9, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ264 : Fin 3 → Fin 1
s₆₅ₗ264 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 265: 路径 (9, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ265 : Fin 3 → Fin 1
s₆₅ₗ265 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 266: 路径 (9, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ266 : Fin 3 → Fin 1
s₆₅ₗ266 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 267: 路径 (9, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ267 : Fin 1 → Fin 1
s₆₅ₗ267 = (λ { fzero → fzero })

--   叶 268: 路径 (9, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ268 : Fin 1 → Fin 1
s₆₅ₗ268 = (λ { fzero → fzero })

--   叶 269: 路径 (9, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ269 : Fin 3 → Fin 1
s₆₅ₗ269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 270: 路径 (9, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ270 : Fin 3 → Fin 1
s₆₅ₗ270 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 271: 路径 (9, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ271 : Fin 3 → Fin 1
s₆₅ₗ271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 272: 路径 (9, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ272 : Fin 3 → Fin 1
s₆₅ₗ272 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 273: 路径 (9, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ273 : Fin 1 → Fin 1
s₆₅ₗ273 = (λ { fzero → fzero })

--   叶 274: 路径 (9, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ274 : Fin 1 → Fin 1
s₆₅ₗ274 = (λ { fzero → fzero })

--   叶 275: 路径 (9, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ275 : Fin 2 → Fin 1
s₆₅ₗ275 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 276: 路径 (9, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ276 : Fin 2 → Fin 1
s₆₅ₗ276 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 277: 路径 (9, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ277 : Fin 2 → Fin 1
s₆₅ₗ277 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 278: 路径 (9, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ278 : Fin 3 → Fin 1
s₆₅ₗ278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 279: 路径 (9, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ279 : Fin 3 → Fin 1
s₆₅ₗ279 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 280: 路径 (9, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ280 : Fin 3 → Fin 1
s₆₅ₗ280 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 281: 路径 (9, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ281 : Fin 3 → Fin 1
s₆₅ₗ281 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 282: 路径 (9, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ282 : Fin 1 → Fin 1
s₆₅ₗ282 = (λ { fzero → fzero })

--   叶 283: 路径 (9, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ283 : Fin 1 → Fin 1
s₆₅ₗ283 = (λ { fzero → fzero })

--   叶 284: 路径 (9, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ284 : Fin 3 → Fin 1
s₆₅ₗ284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 285: 路径 (9, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ285 : Fin 3 → Fin 1
s₆₅ₗ285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 286: 路径 (9, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ286 : Fin 3 → Fin 1
s₆₅ₗ286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 287: 路径 (9, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ287 : Fin 3 → Fin 1
s₆₅ₗ287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 288: 路径 (9, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ288 : Fin 1 → Fin 1
s₆₅ₗ288 = (λ { fzero → fzero })

--   叶 289: 路径 (9, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ289 : Fin 1 → Fin 1
s₆₅ₗ289 = (λ { fzero → fzero })

--   叶 290: 路径 (9, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ290 : Fin 2 → Fin 1
s₆₅ₗ290 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 291: 路径 (9, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ291 : Fin 3 → Fin 1
s₆₅ₗ291 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 292: 路径 (9, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ292 : Fin 3 → Fin 1
s₆₅ₗ292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 293: 路径 (9, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ293 : Fin 3 → Fin 1
s₆₅ₗ293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 294: 路径 (9, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ294 : Fin 3 → Fin 1
s₆₅ₗ294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 295: 路径 (9, 7, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ295 : Fin 1 → Fin 1
s₆₅ₗ295 = (λ { fzero → fzero })

--   叶 296: 路径 (9, 7, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ296 : Fin 1 → Fin 1
s₆₅ₗ296 = (λ { fzero → fzero })

--   叶 297: 路径 (9, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ297 : Fin 3 → Fin 1
s₆₅ₗ297 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 298: 路径 (9, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ298 : Fin 3 → Fin 1
s₆₅ₗ298 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 299: 路径 (9, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ299 : Fin 3 → Fin 1
s₆₅ₗ299 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 300: 路径 (9, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ300 : Fin 3 → Fin 1
s₆₅ₗ300 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 301: 路径 (9, 7, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ301 : Fin 1 → Fin 1
s₆₅ₗ301 = (λ { fzero → fzero })

--   叶 302: 路径 (9, 7, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ302 : Fin 1 → Fin 1
s₆₅ₗ302 = (λ { fzero → fzero })

--   叶 303: 路径 (9, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ303 : Fin 2 → Fin 1
s₆₅ₗ303 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 304: 路径 (9, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ304 : Fin 2 → Fin 1
s₆₅ₗ304 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 305: 路径 (9, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ305 : Fin 3 → Fin 1
s₆₅ₗ305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 306: 路径 (9, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ306 : Fin 3 → Fin 1
s₆₅ₗ306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 307: 路径 (9, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ307 : Fin 3 → Fin 1
s₆₅ₗ307 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 308: 路径 (9, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ308 : Fin 3 → Fin 1
s₆₅ₗ308 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 309: 路径 (9, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ309 : Fin 1 → Fin 1
s₆₅ₗ309 = (λ { fzero → fzero })

--   叶 310: 路径 (9, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ310 : Fin 1 → Fin 1
s₆₅ₗ310 = (λ { fzero → fzero })

--   叶 311: 路径 (9, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ311 : Fin 3 → Fin 1
s₆₅ₗ311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 312: 路径 (9, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ312 : Fin 3 → Fin 1
s₆₅ₗ312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 313: 路径 (9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ313 : Fin 3 → Fin 1
s₆₅ₗ313 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 314: 路径 (9, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ314 : Fin 3 → Fin 1
s₆₅ₗ314 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 315: 路径 (9, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ315 : Fin 1 → Fin 1
s₆₅ₗ315 = (λ { fzero → fzero })

--   叶 316: 路径 (9, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ316 : Fin 1 → Fin 1
s₆₅ₗ316 = (λ { fzero → fzero })

--   叶 317: 路径 (9, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ317 : Fin 2 → Fin 1
s₆₅ₗ317 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 318: 路径 (9, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ318 : Fin 3 → Fin 1
s₆₅ₗ318 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 319: 路径 (9, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ319 : Fin 3 → Fin 1
s₆₅ₗ319 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 320: 路径 (9, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ320 : Fin 3 → Fin 1
s₆₅ₗ320 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 321: 路径 (9, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ321 : Fin 3 → Fin 1
s₆₅ₗ321 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 322: 路径 (9, 7, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ322 : Fin 1 → Fin 1
s₆₅ₗ322 = (λ { fzero → fzero })

--   叶 323: 路径 (9, 7, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ323 : Fin 1 → Fin 1
s₆₅ₗ323 = (λ { fzero → fzero })

--   叶 324: 路径 (9, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ324 : Fin 3 → Fin 1
s₆₅ₗ324 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 325: 路径 (9, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ325 : Fin 3 → Fin 1
s₆₅ₗ325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 326: 路径 (9, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ326 : Fin 3 → Fin 1
s₆₅ₗ326 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 327: 路径 (9, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ327 : Fin 3 → Fin 1
s₆₅ₗ327 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 328: 路径 (9, 7, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ328 : Fin 1 → Fin 1
s₆₅ₗ328 = (λ { fzero → fzero })

--   叶 329: 路径 (9, 7, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ329 : Fin 1 → Fin 1
s₆₅ₗ329 = (λ { fzero → fzero })

--   叶 330: 路径 (9, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ330 : Fin 2 → Fin 1
s₆₅ₗ330 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 331: 路径 (9, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ331 : Fin 2 → Fin 1
s₆₅ₗ331 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 332: 路径 (9, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ332 : Fin 2 → Fin 1
s₆₅ₗ332 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 333: 路径 (9, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ333 : Fin 2 → Fin 1
s₆₅ₗ333 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 334: 路径 (9, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ334 : Fin 3 → Fin 1
s₆₅ₗ334 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 335: 路径 (9, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ335 : Fin 3 → Fin 1
s₆₅ₗ335 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 336: 路径 (9, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ336 : Fin 3 → Fin 1
s₆₅ₗ336 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 337: 路径 (9, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ337 : Fin 3 → Fin 1
s₆₅ₗ337 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 338: 路径 (9, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ338 : Fin 1 → Fin 1
s₆₅ₗ338 = (λ { fzero → fzero })

--   叶 339: 路径 (9, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ339 : Fin 1 → Fin 1
s₆₅ₗ339 = (λ { fzero → fzero })

--   叶 340: 路径 (9, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ340 : Fin 3 → Fin 1
s₆₅ₗ340 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 341: 路径 (9, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ341 : Fin 3 → Fin 1
s₆₅ₗ341 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 342: 路径 (9, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ342 : Fin 3 → Fin 1
s₆₅ₗ342 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 343: 路径 (9, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ343 : Fin 3 → Fin 1
s₆₅ₗ343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 344: 路径 (9, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ344 : Fin 1 → Fin 1
s₆₅ₗ344 = (λ { fzero → fzero })

--   叶 345: 路径 (9, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ345 : Fin 1 → Fin 1
s₆₅ₗ345 = (λ { fzero → fzero })

--   叶 346: 路径 (9, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ346 : Fin 2 → Fin 1
s₆₅ₗ346 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 347: 路径 (9, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ347 : Fin 3 → Fin 1
s₆₅ₗ347 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 348: 路径 (9, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ348 : Fin 3 → Fin 1
s₆₅ₗ348 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 349: 路径 (9, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ349 : Fin 3 → Fin 1
s₆₅ₗ349 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 350: 路径 (9, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ350 : Fin 3 → Fin 1
s₆₅ₗ350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 351: 路径 (9, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ351 : Fin 1 → Fin 1
s₆₅ₗ351 = (λ { fzero → fzero })

--   叶 352: 路径 (9, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ352 : Fin 1 → Fin 1
s₆₅ₗ352 = (λ { fzero → fzero })

--   叶 353: 路径 (9, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ353 : Fin 3 → Fin 1
s₆₅ₗ353 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 354: 路径 (9, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ354 : Fin 3 → Fin 1
s₆₅ₗ354 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 355: 路径 (9, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ355 : Fin 3 → Fin 1
s₆₅ₗ355 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 356: 路径 (9, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ356 : Fin 3 → Fin 1
s₆₅ₗ356 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 357: 路径 (9, 8, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ357 : Fin 1 → Fin 1
s₆₅ₗ357 = (λ { fzero → fzero })

--   叶 358: 路径 (9, 8, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ358 : Fin 1 → Fin 1
s₆₅ₗ358 = (λ { fzero → fzero })

--   叶 359: 路径 (9, 8, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ359 : Fin 2 → Fin 1
s₆₅ₗ359 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 360: 路径 (9, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ360 : Fin 2 → Fin 1
s₆₅ₗ360 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 361: 路径 (9, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ361 : Fin 3 → Fin 1
s₆₅ₗ361 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 362: 路径 (9, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ362 : Fin 3 → Fin 1
s₆₅ₗ362 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 363: 路径 (9, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ363 : Fin 3 → Fin 1
s₆₅ₗ363 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 364: 路径 (9, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ364 : Fin 3 → Fin 1
s₆₅ₗ364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 365: 路径 (9, 8, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ365 : Fin 1 → Fin 1
s₆₅ₗ365 = (λ { fzero → fzero })

--   叶 366: 路径 (9, 8, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ366 : Fin 1 → Fin 1
s₆₅ₗ366 = (λ { fzero → fzero })

--   叶 367: 路径 (9, 8, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ367 : Fin 3 → Fin 1
s₆₅ₗ367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 368: 路径 (9, 8, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ368 : Fin 3 → Fin 1
s₆₅ₗ368 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 369: 路径 (9, 8, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ369 : Fin 3 → Fin 1
s₆₅ₗ369 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 370: 路径 (9, 8, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ370 : Fin 3 → Fin 1
s₆₅ₗ370 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 371: 路径 (9, 8, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ371 : Fin 1 → Fin 1
s₆₅ₗ371 = (λ { fzero → fzero })

--   叶 372: 路径 (9, 8, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ372 : Fin 1 → Fin 1
s₆₅ₗ372 = (λ { fzero → fzero })

--   叶 373: 路径 (9, 8, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ373 : Fin 2 → Fin 1
s₆₅ₗ373 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 374: 路径 (9, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ374 : Fin 3 → Fin 1
s₆₅ₗ374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 375: 路径 (9, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ375 : Fin 3 → Fin 1
s₆₅ₗ375 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 376: 路径 (9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ376 : Fin 3 → Fin 1
s₆₅ₗ376 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 377: 路径 (9, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ377 : Fin 3 → Fin 1
s₆₅ₗ377 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 378: 路径 (9, 8, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ378 : Fin 1 → Fin 1
s₆₅ₗ378 = (λ { fzero → fzero })

--   叶 379: 路径 (9, 8, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ379 : Fin 1 → Fin 1
s₆₅ₗ379 = (λ { fzero → fzero })

--   叶 380: 路径 (9, 8, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ380 : Fin 3 → Fin 1
s₆₅ₗ380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 381: 路径 (9, 8, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ381 : Fin 3 → Fin 1
s₆₅ₗ381 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 382: 路径 (9, 8, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ382 : Fin 3 → Fin 1
s₆₅ₗ382 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 383: 路径 (9, 8, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ383 : Fin 3 → Fin 1
s₆₅ₗ383 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 384: 路径 (9, 8, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ384 : Fin 1 → Fin 1
s₆₅ₗ384 = (λ { fzero → fzero })

--   叶 385: 路径 (9, 8, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ385 : Fin 1 → Fin 1
s₆₅ₗ385 = (λ { fzero → fzero })

--   叶 386: 路径 (9, 8, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ386 : Fin 2 → Fin 1
s₆₅ₗ386 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 387: 路径 (9, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ387 : Fin 2 → Fin 1
s₆₅ₗ387 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 388: 路径 (9, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ388 : Fin 2 → Fin 1
s₆₅ₗ388 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 389: 路径 (9, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ389 : Fin 3 → Fin 1
s₆₅ₗ389 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 390: 路径 (9, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ390 : Fin 3 → Fin 1
s₆₅ₗ390 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 391: 路径 (9, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ391 : Fin 3 → Fin 1
s₆₅ₗ391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 392: 路径 (9, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ392 : Fin 3 → Fin 1
s₆₅ₗ392 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 393: 路径 (9, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ393 : Fin 1 → Fin 1
s₆₅ₗ393 = (λ { fzero → fzero })

--   叶 394: 路径 (9, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ394 : Fin 1 → Fin 1
s₆₅ₗ394 = (λ { fzero → fzero })

--   叶 395: 路径 (9, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ395 : Fin 3 → Fin 1
s₆₅ₗ395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 396: 路径 (9, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ396 : Fin 3 → Fin 1
s₆₅ₗ396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 397: 路径 (9, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ397 : Fin 3 → Fin 1
s₆₅ₗ397 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 398: 路径 (9, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ398 : Fin 3 → Fin 1
s₆₅ₗ398 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 399: 路径 (9, 8, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ399 : Fin 1 → Fin 1
s₆₅ₗ399 = (λ { fzero → fzero })

--   叶 400: 路径 (9, 8, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ400 : Fin 1 → Fin 1
s₆₅ₗ400 = (λ { fzero → fzero })

--   叶 401: 路径 (9, 8, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ401 : Fin 2 → Fin 1
s₆₅ₗ401 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 402: 路径 (9, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ402 : Fin 3 → Fin 1
s₆₅ₗ402 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 403: 路径 (9, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ403 : Fin 3 → Fin 1
s₆₅ₗ403 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 404: 路径 (9, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ404 : Fin 3 → Fin 1
s₆₅ₗ404 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 405: 路径 (9, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ405 : Fin 3 → Fin 1
s₆₅ₗ405 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 406: 路径 (9, 8, 7, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ406 : Fin 1 → Fin 1
s₆₅ₗ406 = (λ { fzero → fzero })

--   叶 407: 路径 (9, 8, 7, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ407 : Fin 1 → Fin 1
s₆₅ₗ407 = (λ { fzero → fzero })

--   叶 408: 路径 (9, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ408 : Fin 3 → Fin 1
s₆₅ₗ408 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 409: 路径 (9, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ409 : Fin 3 → Fin 1
s₆₅ₗ409 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 410: 路径 (9, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ410 : Fin 3 → Fin 1
s₆₅ₗ410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 411: 路径 (9, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ411 : Fin 3 → Fin 1
s₆₅ₗ411 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 412: 路径 (9, 8, 7, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ412 : Fin 1 → Fin 1
s₆₅ₗ412 = (λ { fzero → fzero })

--   叶 413: 路径 (9, 8, 7, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ413 : Fin 1 → Fin 1
s₆₅ₗ413 = (λ { fzero → fzero })

--   叶 414: 路径 (9, 8, 7, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ414 : Fin 2 → Fin 1
s₆₅ₗ414 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 415: 路径 (9, 8, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ415 : Fin 2 → Fin 1
s₆₅ₗ415 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 416: 路径 (9, 8, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ416 : Fin 3 → Fin 1
s₆₅ₗ416 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 417: 路径 (9, 8, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ417 : Fin 3 → Fin 1
s₆₅ₗ417 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 418: 路径 (9, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ418 : Fin 3 → Fin 1
s₆₅ₗ418 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 419: 路径 (9, 8, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ419 : Fin 3 → Fin 1
s₆₅ₗ419 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 420: 路径 (9, 8, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ420 : Fin 1 → Fin 1
s₆₅ₗ420 = (λ { fzero → fzero })

--   叶 421: 路径 (9, 8, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ421 : Fin 1 → Fin 1
s₆₅ₗ421 = (λ { fzero → fzero })

--   叶 422: 路径 (9, 8, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ422 : Fin 3 → Fin 1
s₆₅ₗ422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 423: 路径 (9, 8, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ423 : Fin 3 → Fin 1
s₆₅ₗ423 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 424: 路径 (9, 8, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ424 : Fin 3 → Fin 1
s₆₅ₗ424 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 425: 路径 (9, 8, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ425 : Fin 3 → Fin 1
s₆₅ₗ425 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 426: 路径 (9, 8, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ426 : Fin 1 → Fin 1
s₆₅ₗ426 = (λ { fzero → fzero })

--   叶 427: 路径 (9, 8, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ427 : Fin 1 → Fin 1
s₆₅ₗ427 = (λ { fzero → fzero })

--   叶 428: 路径 (9, 8, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ428 : Fin 2 → Fin 1
s₆₅ₗ428 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 429: 路径 (9, 8, 7, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ429 : Fin 3 → Fin 1
s₆₅ₗ429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 430: 路径 (9, 8, 7, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ430 : Fin 3 → Fin 1
s₆₅ₗ430 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 431: 路径 (9, 8, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ431 : Fin 3 → Fin 1
s₆₅ₗ431 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 432: 路径 (9, 8, 7, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ432 : Fin 3 → Fin 1
s₆₅ₗ432 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 433: 路径 (9, 8, 7, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ433 : Fin 1 → Fin 1
s₆₅ₗ433 = (λ { fzero → fzero })

--   叶 434: 路径 (9, 8, 7, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ434 : Fin 1 → Fin 1
s₆₅ₗ434 = (λ { fzero → fzero })

--   叶 435: 路径 (9, 8, 7, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ435 : Fin 3 → Fin 1
s₆₅ₗ435 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 436: 路径 (9, 8, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ436 : Fin 3 → Fin 1
s₆₅ₗ436 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 437: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ437 : Fin 3 → Fin 1
s₆₅ₗ437 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 438: 路径 (9, 8, 7, 6, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ438 : Fin 3 → Fin 1
s₆₅ₗ438 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 439: 路径 (9, 8, 7, 6, 5, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ439 : Fin 1 → Fin 1
s₆₅ₗ439 = (λ { fzero → fzero })

--   叶 440: 路径 (9, 8, 7, 6, 5, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ440 : Fin 1 → Fin 1
s₆₅ₗ440 = (λ { fzero → fzero })

--   叶 441: 路径 (9, 8, 7, 6, 5, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ441 : Fin 2 → Fin 1
s₆₅ₗ441 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 442: 路径 (9, 8, 7, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ442 : Fin 2 → Fin 1
s₆₅ₗ442 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 443: 路径 (9, 8, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ443 : Fin 2 → Fin 1
s₆₅ₗ443 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 444: 路径 (9, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ444 : Fin 2 → Fin 1
s₆₅ₗ444 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 445: 路径 (9, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ445 : Fin 2 → Fin 1
s₆₅ₗ445 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 446: 路径 (9, 9), 选格 [0, 1], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ446 : Fin 2 → Fin 1
s₆₅ₗ446 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

sub₆₅k₀t₉ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))
sub₆₅k₀t₉ = upto (s≤s (s≤s (s≤s z≤n)))
    ((lf₆₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ446 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ445 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ444 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ443 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ442 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ441 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ440 (λ { fzero → refl }) ≤-refl)
                    , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ439 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ438 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ437 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ436 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ435 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ434 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ433 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ432 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ431 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ430 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ428 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ427 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ426 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ425 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ424 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ423 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ421 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ420 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ419 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ418 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ417 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ416 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ415 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ414 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ413 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ412 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ411 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ409 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ408 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ407 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ406 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ405 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ404 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ403 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ402 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ401 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ400 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ399 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ398 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ397 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ394 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ393 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ392 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ390 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ389 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ388 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ387 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ386 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ385 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ384 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ383 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ382 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ381 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ379 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ378 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ377 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ376 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ375 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ373 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ372 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ371 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ370 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ369 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ368 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ366 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ365 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ363 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ362 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ361 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ360 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ359 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ358 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ357 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ356 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ355 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ354 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ353 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ352 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ351 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ349 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ348 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ347 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ346 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ345 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ344 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ342 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ341 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ340 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ339 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ338 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ337 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ336 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ335 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ334 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ333 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ332 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ331 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ330 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ329 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ328 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ327 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ326 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ324 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ323 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ322 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ321 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ320 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ319 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ318 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ317 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ316 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ315 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ314 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ313 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ310 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ309 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ308 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ307 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ304 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ303 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ302 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ301 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ300 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ299 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ298 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ297 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ296 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ295 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ291 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ290 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ289 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ288 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ283 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ282 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ281 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ280 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ279 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ277 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ276 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ275 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ274 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ273 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ272 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ270 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ268 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ267 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ266 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ265 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ264 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ263 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ262 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ261 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ260 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ259 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ258 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ257 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ256 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ255 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ254 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ253 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ252 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ251 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ250 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ248 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ247 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ246 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ244 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ243 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ242 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ241 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ240 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ236 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ235 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ234 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ233 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ228 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ227 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

-- 子树 10: 路径 (10), 262 片叶子
--   叶 447: 路径 (10, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ447 : Fin 3 → Fin 1
s₆₅ₗ447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 448: 路径 (10, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ448 : Fin 3 → Fin 1
s₆₅ₗ448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 449: 路径 (10, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ449 : Fin 3 → Fin 1
s₆₅ₗ449 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 450: 路径 (10, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ450 : Fin 3 → Fin 1
s₆₅ₗ450 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 451: 路径 (10, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ451 : Fin 1 → Fin 1
s₆₅ₗ451 = (λ { fzero → fzero })

--   叶 452: 路径 (10, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ452 : Fin 1 → Fin 1
s₆₅ₗ452 = (λ { fzero → fzero })

--   叶 453: 路径 (10, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ453 : Fin 3 → Fin 1
s₆₅ₗ453 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 454: 路径 (10, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ454 : Fin 3 → Fin 1
s₆₅ₗ454 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 455: 路径 (10, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ455 : Fin 3 → Fin 1
s₆₅ₗ455 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 456: 路径 (10, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ456 : Fin 3 → Fin 1
s₆₅ₗ456 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 457: 路径 (10, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ457 : Fin 1 → Fin 1
s₆₅ₗ457 = (λ { fzero → fzero })

--   叶 458: 路径 (10, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ458 : Fin 1 → Fin 1
s₆₅ₗ458 = (λ { fzero → fzero })

--   叶 459: 路径 (10, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ459 : Fin 2 → Fin 1
s₆₅ₗ459 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 460: 路径 (10, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ460 : Fin 3 → Fin 1
s₆₅ₗ460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 461: 路径 (10, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ461 : Fin 3 → Fin 1
s₆₅ₗ461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 462: 路径 (10, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ462 : Fin 3 → Fin 1
s₆₅ₗ462 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 463: 路径 (10, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ463 : Fin 3 → Fin 1
s₆₅ₗ463 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 464: 路径 (10, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ464 : Fin 1 → Fin 1
s₆₅ₗ464 = (λ { fzero → fzero })

--   叶 465: 路径 (10, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ465 : Fin 1 → Fin 1
s₆₅ₗ465 = (λ { fzero → fzero })

--   叶 466: 路径 (10, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ466 : Fin 3 → Fin 1
s₆₅ₗ466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 467: 路径 (10, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ467 : Fin 3 → Fin 1
s₆₅ₗ467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 468: 路径 (10, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ468 : Fin 3 → Fin 1
s₆₅ₗ468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 469: 路径 (10, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ469 : Fin 3 → Fin 1
s₆₅ₗ469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 470: 路径 (10, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ470 : Fin 1 → Fin 1
s₆₅ₗ470 = (λ { fzero → fzero })

--   叶 471: 路径 (10, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ471 : Fin 1 → Fin 1
s₆₅ₗ471 = (λ { fzero → fzero })

--   叶 472: 路径 (10, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ472 : Fin 2 → Fin 1
s₆₅ₗ472 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 473: 路径 (10, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ473 : Fin 2 → Fin 1
s₆₅ₗ473 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 474: 路径 (10, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ474 : Fin 3 → Fin 1
s₆₅ₗ474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 475: 路径 (10, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ475 : Fin 3 → Fin 1
s₆₅ₗ475 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 476: 路径 (10, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ476 : Fin 3 → Fin 1
s₆₅ₗ476 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 477: 路径 (10, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ477 : Fin 3 → Fin 1
s₆₅ₗ477 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 478: 路径 (10, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ478 : Fin 1 → Fin 1
s₆₅ₗ478 = (λ { fzero → fzero })

--   叶 479: 路径 (10, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ479 : Fin 1 → Fin 1
s₆₅ₗ479 = (λ { fzero → fzero })

--   叶 480: 路径 (10, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ480 : Fin 3 → Fin 1
s₆₅ₗ480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 481: 路径 (10, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ481 : Fin 3 → Fin 1
s₆₅ₗ481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 482: 路径 (10, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ482 : Fin 3 → Fin 1
s₆₅ₗ482 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 483: 路径 (10, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ483 : Fin 3 → Fin 1
s₆₅ₗ483 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 484: 路径 (10, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ484 : Fin 1 → Fin 1
s₆₅ₗ484 = (λ { fzero → fzero })

--   叶 485: 路径 (10, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ485 : Fin 1 → Fin 1
s₆₅ₗ485 = (λ { fzero → fzero })

--   叶 486: 路径 (10, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ486 : Fin 2 → Fin 1
s₆₅ₗ486 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 487: 路径 (10, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ487 : Fin 3 → Fin 1
s₆₅ₗ487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 488: 路径 (10, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ488 : Fin 3 → Fin 1
s₆₅ₗ488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 489: 路径 (10, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ489 : Fin 3 → Fin 1
s₆₅ₗ489 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 490: 路径 (10, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ490 : Fin 3 → Fin 1
s₆₅ₗ490 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 491: 路径 (10, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ491 : Fin 1 → Fin 1
s₆₅ₗ491 = (λ { fzero → fzero })

--   叶 492: 路径 (10, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ492 : Fin 1 → Fin 1
s₆₅ₗ492 = (λ { fzero → fzero })

--   叶 493: 路径 (10, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ493 : Fin 3 → Fin 1
s₆₅ₗ493 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 494: 路径 (10, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ494 : Fin 3 → Fin 1
s₆₅ₗ494 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 495: 路径 (10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ495 : Fin 3 → Fin 1
s₆₅ₗ495 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 496: 路径 (10, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ496 : Fin 3 → Fin 1
s₆₅ₗ496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 497: 路径 (10, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ497 : Fin 1 → Fin 1
s₆₅ₗ497 = (λ { fzero → fzero })

--   叶 498: 路径 (10, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ498 : Fin 1 → Fin 1
s₆₅ₗ498 = (λ { fzero → fzero })

--   叶 499: 路径 (10, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ499 : Fin 2 → Fin 1
s₆₅ₗ499 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 500: 路径 (10, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ500 : Fin 2 → Fin 1
s₆₅ₗ500 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 501: 路径 (10, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ501 : Fin 2 → Fin 1
s₆₅ₗ501 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 502: 路径 (10, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ502 : Fin 3 → Fin 1
s₆₅ₗ502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 503: 路径 (10, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ503 : Fin 3 → Fin 1
s₆₅ₗ503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 504: 路径 (10, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ504 : Fin 3 → Fin 1
s₆₅ₗ504 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 505: 路径 (10, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ505 : Fin 3 → Fin 1
s₆₅ₗ505 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 506: 路径 (10, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ506 : Fin 1 → Fin 1
s₆₅ₗ506 = (λ { fzero → fzero })

--   叶 507: 路径 (10, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ507 : Fin 1 → Fin 1
s₆₅ₗ507 = (λ { fzero → fzero })

--   叶 508: 路径 (10, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ508 : Fin 3 → Fin 1
s₆₅ₗ508 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 509: 路径 (10, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ509 : Fin 3 → Fin 1
s₆₅ₗ509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 510: 路径 (10, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ510 : Fin 3 → Fin 1
s₆₅ₗ510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 511: 路径 (10, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ511 : Fin 3 → Fin 1
s₆₅ₗ511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 512: 路径 (10, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ512 : Fin 1 → Fin 1
s₆₅ₗ512 = (λ { fzero → fzero })

--   叶 513: 路径 (10, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ513 : Fin 1 → Fin 1
s₆₅ₗ513 = (λ { fzero → fzero })

--   叶 514: 路径 (10, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ514 : Fin 2 → Fin 1
s₆₅ₗ514 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 515: 路径 (10, 7, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ515 : Fin 3 → Fin 1
s₆₅ₗ515 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 516: 路径 (10, 7, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ516 : Fin 3 → Fin 1
s₆₅ₗ516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 517: 路径 (10, 7, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ517 : Fin 3 → Fin 1
s₆₅ₗ517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 518: 路径 (10, 7, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ518 : Fin 3 → Fin 1
s₆₅ₗ518 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 519: 路径 (10, 7, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ519 : Fin 1 → Fin 1
s₆₅ₗ519 = (λ { fzero → fzero })

--   叶 520: 路径 (10, 7, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ520 : Fin 1 → Fin 1
s₆₅ₗ520 = (λ { fzero → fzero })

--   叶 521: 路径 (10, 7, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ521 : Fin 3 → Fin 1
s₆₅ₗ521 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 522: 路径 (10, 7, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ522 : Fin 3 → Fin 1
s₆₅ₗ522 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 523: 路径 (10, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ523 : Fin 3 → Fin 1
s₆₅ₗ523 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 524: 路径 (10, 7, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ524 : Fin 3 → Fin 1
s₆₅ₗ524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 525: 路径 (10, 7, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ525 : Fin 1 → Fin 1
s₆₅ₗ525 = (λ { fzero → fzero })

--   叶 526: 路径 (10, 7, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ526 : Fin 1 → Fin 1
s₆₅ₗ526 = (λ { fzero → fzero })

--   叶 527: 路径 (10, 7, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ527 : Fin 2 → Fin 1
s₆₅ₗ527 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 528: 路径 (10, 7, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ528 : Fin 2 → Fin 1
s₆₅ₗ528 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 529: 路径 (10, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ529 : Fin 3 → Fin 1
s₆₅ₗ529 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 530: 路径 (10, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ530 : Fin 3 → Fin 1
s₆₅ₗ530 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 531: 路径 (10, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ531 : Fin 3 → Fin 1
s₆₅ₗ531 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 532: 路径 (10, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ532 : Fin 3 → Fin 1
s₆₅ₗ532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 533: 路径 (10, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ533 : Fin 1 → Fin 1
s₆₅ₗ533 = (λ { fzero → fzero })

--   叶 534: 路径 (10, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ534 : Fin 1 → Fin 1
s₆₅ₗ534 = (λ { fzero → fzero })

--   叶 535: 路径 (10, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ535 : Fin 3 → Fin 1
s₆₅ₗ535 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 536: 路径 (10, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ536 : Fin 3 → Fin 1
s₆₅ₗ536 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 537: 路径 (10, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ537 : Fin 3 → Fin 1
s₆₅ₗ537 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 538: 路径 (10, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ538 : Fin 3 → Fin 1
s₆₅ₗ538 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 539: 路径 (10, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ539 : Fin 1 → Fin 1
s₆₅ₗ539 = (λ { fzero → fzero })

--   叶 540: 路径 (10, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ540 : Fin 1 → Fin 1
s₆₅ₗ540 = (λ { fzero → fzero })

--   叶 541: 路径 (10, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ541 : Fin 2 → Fin 1
s₆₅ₗ541 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 542: 路径 (10, 7, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ542 : Fin 3 → Fin 1
s₆₅ₗ542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 543: 路径 (10, 7, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ543 : Fin 3 → Fin 1
s₆₅ₗ543 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 544: 路径 (10, 7, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ544 : Fin 3 → Fin 1
s₆₅ₗ544 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 545: 路径 (10, 7, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ545 : Fin 3 → Fin 1
s₆₅ₗ545 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 546: 路径 (10, 7, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ546 : Fin 1 → Fin 1
s₆₅ₗ546 = (λ { fzero → fzero })

--   叶 547: 路径 (10, 7, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ547 : Fin 1 → Fin 1
s₆₅ₗ547 = (λ { fzero → fzero })

--   叶 548: 路径 (10, 7, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ548 : Fin 3 → Fin 1
s₆₅ₗ548 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 549: 路径 (10, 7, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ549 : Fin 3 → Fin 1
s₆₅ₗ549 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 550: 路径 (10, 7, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ550 : Fin 3 → Fin 1
s₆₅ₗ550 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 551: 路径 (10, 7, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ551 : Fin 3 → Fin 1
s₆₅ₗ551 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 552: 路径 (10, 7, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ552 : Fin 1 → Fin 1
s₆₅ₗ552 = (λ { fzero → fzero })

--   叶 553: 路径 (10, 7, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ553 : Fin 1 → Fin 1
s₆₅ₗ553 = (λ { fzero → fzero })

--   叶 554: 路径 (10, 7, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ554 : Fin 2 → Fin 1
s₆₅ₗ554 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 555: 路径 (10, 7, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ555 : Fin 2 → Fin 1
s₆₅ₗ555 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 556: 路径 (10, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ556 : Fin 2 → Fin 1
s₆₅ₗ556 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 557: 路径 (10, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ557 : Fin 2 → Fin 1
s₆₅ₗ557 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 558: 路径 (10, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ558 : Fin 3 → Fin 1
s₆₅ₗ558 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 559: 路径 (10, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ559 : Fin 3 → Fin 1
s₆₅ₗ559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 560: 路径 (10, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ560 : Fin 3 → Fin 1
s₆₅ₗ560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 561: 路径 (10, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ561 : Fin 3 → Fin 1
s₆₅ₗ561 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 562: 路径 (10, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ562 : Fin 1 → Fin 1
s₆₅ₗ562 = (λ { fzero → fzero })

--   叶 563: 路径 (10, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ563 : Fin 1 → Fin 1
s₆₅ₗ563 = (λ { fzero → fzero })

--   叶 564: 路径 (10, 8, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ564 : Fin 3 → Fin 1
s₆₅ₗ564 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 565: 路径 (10, 8, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ565 : Fin 3 → Fin 1
s₆₅ₗ565 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 566: 路径 (10, 8, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ566 : Fin 3 → Fin 1
s₆₅ₗ566 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 567: 路径 (10, 8, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ567 : Fin 3 → Fin 1
s₆₅ₗ567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 568: 路径 (10, 8, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ568 : Fin 1 → Fin 1
s₆₅ₗ568 = (λ { fzero → fzero })

--   叶 569: 路径 (10, 8, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ569 : Fin 1 → Fin 1
s₆₅ₗ569 = (λ { fzero → fzero })

--   叶 570: 路径 (10, 8, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ570 : Fin 2 → Fin 1
s₆₅ₗ570 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 571: 路径 (10, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ571 : Fin 3 → Fin 1
s₆₅ₗ571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 572: 路径 (10, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ572 : Fin 3 → Fin 1
s₆₅ₗ572 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 573: 路径 (10, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ573 : Fin 3 → Fin 1
s₆₅ₗ573 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 574: 路径 (10, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ574 : Fin 3 → Fin 1
s₆₅ₗ574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 575: 路径 (10, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ575 : Fin 1 → Fin 1
s₆₅ₗ575 = (λ { fzero → fzero })

--   叶 576: 路径 (10, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ576 : Fin 1 → Fin 1
s₆₅ₗ576 = (λ { fzero → fzero })

--   叶 577: 路径 (10, 8, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ577 : Fin 3 → Fin 1
s₆₅ₗ577 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 578: 路径 (10, 8, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ578 : Fin 3 → Fin 1
s₆₅ₗ578 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 579: 路径 (10, 8, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ579 : Fin 3 → Fin 1
s₆₅ₗ579 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 580: 路径 (10, 8, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ580 : Fin 3 → Fin 1
s₆₅ₗ580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 581: 路径 (10, 8, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ581 : Fin 1 → Fin 1
s₆₅ₗ581 = (λ { fzero → fzero })

--   叶 582: 路径 (10, 8, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ582 : Fin 1 → Fin 1
s₆₅ₗ582 = (λ { fzero → fzero })

--   叶 583: 路径 (10, 8, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ583 : Fin 2 → Fin 1
s₆₅ₗ583 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 584: 路径 (10, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ584 : Fin 2 → Fin 1
s₆₅ₗ584 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 585: 路径 (10, 8, 6), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ585 : Fin 1 → Fin 3 → Trit
A₆₅ₗ585 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ585 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ585 c k) ⊗ (ω₆₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ585 fzero fzero = refl
orth₆₅ₗ585 fzero (fsuc fzero) = refl
orth₆₅ₗ585 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ585 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ585 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ585 = line-bound≡ B₆₅ A₆₅ₗ585 9 refl

--   叶 586: 路径 (10, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ586 : Fin 3 → Fin 1
s₆₅ₗ586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 587: 路径 (10, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ587 : Fin 3 → Fin 1
s₆₅ₗ587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 588: 路径 (10, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ588 : Fin 3 → Fin 1
s₆₅ₗ588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 589: 路径 (10, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ589 : Fin 3 → Fin 1
s₆₅ₗ589 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 590: 路径 (10, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ590 : Fin 1 → Fin 1
s₆₅ₗ590 = (λ { fzero → fzero })

--   叶 591: 路径 (10, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ591 : Fin 1 → Fin 1
s₆₅ₗ591 = (λ { fzero → fzero })

--   叶 592: 路径 (10, 8, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ592 : Fin 3 → Fin 1
s₆₅ₗ592 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 593: 路径 (10, 8, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ593 : Fin 3 → Fin 1
s₆₅ₗ593 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 594: 路径 (10, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ594 : Fin 3 → Fin 1
s₆₅ₗ594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 595: 路径 (10, 8, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ595 : Fin 3 → Fin 1
s₆₅ₗ595 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 596: 路径 (10, 8, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ596 : Fin 1 → Fin 1
s₆₅ₗ596 = (λ { fzero → fzero })

--   叶 597: 路径 (10, 8, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ597 : Fin 1 → Fin 1
s₆₅ₗ597 = (λ { fzero → fzero })

--   叶 598: 路径 (10, 8, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ598 : Fin 2 → Fin 1
s₆₅ₗ598 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 599: 路径 (10, 8, 7, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ599 : Fin 3 → Fin 1
s₆₅ₗ599 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 600: 路径 (10, 8, 7, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ600 : Fin 3 → Fin 1
s₆₅ₗ600 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 601: 路径 (10, 8, 7, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ601 : Fin 3 → Fin 1
s₆₅ₗ601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 602: 路径 (10, 8, 7, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ602 : Fin 3 → Fin 1
s₆₅ₗ602 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 603: 路径 (10, 8, 7, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ603 : Fin 1 → Fin 1
s₆₅ₗ603 = (λ { fzero → fzero })

--   叶 604: 路径 (10, 8, 7, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ604 : Fin 1 → Fin 1
s₆₅ₗ604 = (λ { fzero → fzero })

--   叶 605: 路径 (10, 8, 7, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ605 : Fin 3 → Fin 1
s₆₅ₗ605 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 606: 路径 (10, 8, 7, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ606 : Fin 3 → Fin 1
s₆₅ₗ606 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 607: 路径 (10, 8, 7, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ607 : Fin 3 → Fin 1
s₆₅ₗ607 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 608: 路径 (10, 8, 7, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ608 : Fin 3 → Fin 1
s₆₅ₗ608 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 609: 路径 (10, 8, 7, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ609 : Fin 1 → Fin 1
s₆₅ₗ609 = (λ { fzero → fzero })

--   叶 610: 路径 (10, 8, 7, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ610 : Fin 1 → Fin 1
s₆₅ₗ610 = (λ { fzero → fzero })

--   叶 611: 路径 (10, 8, 7, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ611 : Fin 2 → Fin 1
s₆₅ₗ611 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 612: 路径 (10, 8, 7, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ612 : Fin 2 → Fin 1
s₆₅ₗ612 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 613: 路径 (10, 8, 7, 6), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ613 : Fin 1 → Fin 3 → Trit
A₆₅ₗ613 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ613 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ613 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ613 fzero fzero = refl
orth₆₅ₗ613 fzero (fsuc fzero) = refl
orth₆₅ₗ613 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ613 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ613 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ613 = line-bound≡ B₆₅ A₆₅ₗ613 9 refl

--   叶 614: 路径 (10, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ614 : Fin 2 → Fin 1
s₆₅ₗ614 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 615: 路径 (10, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ615 : Fin 2 → Fin 1
s₆₅ₗ615 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 616: 路径 (10, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ616 : Fin 3 → Fin 1
s₆₅ₗ616 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 617: 路径 (10, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ617 : Fin 3 → Fin 1
s₆₅ₗ617 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 618: 路径 (10, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ618 : Fin 3 → Fin 1
s₆₅ₗ618 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 619: 路径 (10, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ619 : Fin 3 → Fin 1
s₆₅ₗ619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 620: 路径 (10, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ620 : Fin 1 → Fin 1
s₆₅ₗ620 = (λ { fzero → fzero })

--   叶 621: 路径 (10, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ621 : Fin 1 → Fin 1
s₆₅ₗ621 = (λ { fzero → fzero })

--   叶 622: 路径 (10, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ622 : Fin 3 → Fin 1
s₆₅ₗ622 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 623: 路径 (10, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ623 : Fin 3 → Fin 1
s₆₅ₗ623 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 624: 路径 (10, 9, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ624 : Fin 3 → Fin 1
s₆₅ₗ624 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 625: 路径 (10, 9, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ625 : Fin 3 → Fin 1
s₆₅ₗ625 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 626: 路径 (10, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ626 : Fin 1 → Fin 1
s₆₅ₗ626 = (λ { fzero → fzero })

--   叶 627: 路径 (10, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ627 : Fin 1 → Fin 1
s₆₅ₗ627 = (λ { fzero → fzero })

--   叶 628: 路径 (10, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ628 : Fin 2 → Fin 1
s₆₅ₗ628 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 629: 路径 (10, 9, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ629 : Fin 1 → Fin 3 → Trit
A₆₅ₗ629 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ629 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ629 c k) ⊗ (ω₆₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ629 fzero fzero = refl
orth₆₅ₗ629 fzero (fsuc fzero) = refl
orth₆₅ₗ629 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ629 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ629 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ629 = line-bound≡ B₆₅ A₆₅ₗ629 9 refl

--   叶 630: 路径 (10, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ630 : Fin 3 → Fin 1
s₆₅ₗ630 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 631: 路径 (10, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ631 : Fin 3 → Fin 1
s₆₅ₗ631 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 632: 路径 (10, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ632 : Fin 3 → Fin 1
s₆₅ₗ632 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 633: 路径 (10, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ633 : Fin 3 → Fin 1
s₆₅ₗ633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 634: 路径 (10, 9, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ634 : Fin 1 → Fin 1
s₆₅ₗ634 = (λ { fzero → fzero })

--   叶 635: 路径 (10, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ635 : Fin 1 → Fin 1
s₆₅ₗ635 = (λ { fzero → fzero })

--   叶 636: 路径 (10, 9, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ636 : Fin 3 → Fin 1
s₆₅ₗ636 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 637: 路径 (10, 9, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ637 : Fin 3 → Fin 1
s₆₅ₗ637 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 638: 路径 (10, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ638 : Fin 3 → Fin 1
s₆₅ₗ638 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 639: 路径 (10, 9, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ639 : Fin 3 → Fin 1
s₆₅ₗ639 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 640: 路径 (10, 9, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ640 : Fin 1 → Fin 1
s₆₅ₗ640 = (λ { fzero → fzero })

--   叶 641: 路径 (10, 9, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ641 : Fin 1 → Fin 1
s₆₅ₗ641 = (λ { fzero → fzero })

--   叶 642: 路径 (10, 9, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ642 : Fin 2 → Fin 1
s₆₅ₗ642 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 643: 路径 (10, 9, 6, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ643 : Fin 1 → Fin 3 → Trit
A₆₅ₗ643 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ643 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ643 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ643 fzero fzero = refl
orth₆₅ₗ643 fzero (fsuc fzero) = refl
orth₆₅ₗ643 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ643 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ643 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ643 = line-bound≡ B₆₅ A₆₅ₗ643 9 refl

--   叶 644: 路径 (10, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ644 : Fin 2 → Fin 1
s₆₅ₗ644 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 645: 路径 (10, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ645 : Fin 3 → Fin 1
s₆₅ₗ645 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 646: 路径 (10, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ646 : Fin 3 → Fin 1
s₆₅ₗ646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 647: 路径 (10, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ647 : Fin 3 → Fin 1
s₆₅ₗ647 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 648: 路径 (10, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ648 : Fin 3 → Fin 1
s₆₅ₗ648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 649: 路径 (10, 9, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ649 : Fin 1 → Fin 1
s₆₅ₗ649 = (λ { fzero → fzero })

--   叶 650: 路径 (10, 9, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ650 : Fin 1 → Fin 1
s₆₅ₗ650 = (λ { fzero → fzero })

--   叶 651: 路径 (10, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ651 : Fin 3 → Fin 1
s₆₅ₗ651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 652: 路径 (10, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ652 : Fin 3 → Fin 1
s₆₅ₗ652 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 653: 路径 (10, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ653 : Fin 3 → Fin 1
s₆₅ₗ653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 654: 路径 (10, 9, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ654 : Fin 3 → Fin 1
s₆₅ₗ654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 655: 路径 (10, 9, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ655 : Fin 1 → Fin 1
s₆₅ₗ655 = (λ { fzero → fzero })

--   叶 656: 路径 (10, 9, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ656 : Fin 1 → Fin 1
s₆₅ₗ656 = (λ { fzero → fzero })

--   叶 657: 路径 (10, 9, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ657 : Fin 2 → Fin 1
s₆₅ₗ657 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 658: 路径 (10, 9, 7, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ658 : Fin 1 → Fin 3 → Trit
A₆₅ₗ658 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ658 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ658 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ658 fzero fzero = refl
orth₆₅ₗ658 fzero (fsuc fzero) = refl
orth₆₅ₗ658 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ658 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ658 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ658 = line-bound≡ B₆₅ A₆₅ₗ658 9 refl

--   叶 659: 路径 (10, 9, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ659 : Fin 3 → Fin 1
s₆₅ₗ659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 660: 路径 (10, 9, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ660 : Fin 3 → Fin 1
s₆₅ₗ660 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 661: 路径 (10, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ661 : Fin 3 → Fin 1
s₆₅ₗ661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 662: 路径 (10, 9, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ662 : Fin 3 → Fin 1
s₆₅ₗ662 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 663: 路径 (10, 9, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ663 : Fin 1 → Fin 1
s₆₅ₗ663 = (λ { fzero → fzero })

--   叶 664: 路径 (10, 9, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ664 : Fin 1 → Fin 1
s₆₅ₗ664 = (λ { fzero → fzero })

--   叶 665: 路径 (10, 9, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ665 : Fin 3 → Fin 1
s₆₅ₗ665 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 666: 路径 (10, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ666 : Fin 3 → Fin 1
s₆₅ₗ666 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 667: 路径 (10, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ667 : Fin 3 → Fin 1
s₆₅ₗ667 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 668: 路径 (10, 9, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ668 : Fin 3 → Fin 1
s₆₅ₗ668 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 669: 路径 (10, 9, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ669 : Fin 1 → Fin 1
s₆₅ₗ669 = (λ { fzero → fzero })

--   叶 670: 路径 (10, 9, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ670 : Fin 1 → Fin 1
s₆₅ₗ670 = (λ { fzero → fzero })

--   叶 671: 路径 (10, 9, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ671 : Fin 2 → Fin 1
s₆₅ₗ671 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 672: 路径 (10, 9, 7, 6, 5), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ672 : Fin 1 → Fin 3 → Trit
A₆₅ₗ672 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ672 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ672 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ672 fzero fzero = refl
orth₆₅ₗ672 fzero (fsuc fzero) = refl
orth₆₅ₗ672 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ672 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ672 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ672 = line-bound≡ B₆₅ A₆₅ₗ672 9 refl

--   叶 673: 路径 (10, 9, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ673 : Fin 2 → Fin 1
s₆₅ₗ673 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 674: 路径 (10, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ674 : Fin 2 → Fin 1
s₆₅ₗ674 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 675: 路径 (10, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ675 : Fin 3 → Fin 1
s₆₅ₗ675 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 676: 路径 (10, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ676 : Fin 3 → Fin 1
s₆₅ₗ676 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 677: 路径 (10, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ677 : Fin 3 → Fin 1
s₆₅ₗ677 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 678: 路径 (10, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ678 : Fin 3 → Fin 1
s₆₅ₗ678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 679: 路径 (10, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ679 : Fin 1 → Fin 1
s₆₅ₗ679 = (λ { fzero → fzero })

--   叶 680: 路径 (10, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ680 : Fin 1 → Fin 1
s₆₅ₗ680 = (λ { fzero → fzero })

--   叶 681: 路径 (10, 9, 8, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ681 : Fin 3 → Fin 1
s₆₅ₗ681 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 682: 路径 (10, 9, 8, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ682 : Fin 3 → Fin 1
s₆₅ₗ682 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 683: 路径 (10, 9, 8, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ683 : Fin 3 → Fin 1
s₆₅ₗ683 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 684: 路径 (10, 9, 8, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ684 : Fin 3 → Fin 1
s₆₅ₗ684 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 685: 路径 (10, 9, 8, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ685 : Fin 1 → Fin 1
s₆₅ₗ685 = (λ { fzero → fzero })

--   叶 686: 路径 (10, 9, 8, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ686 : Fin 1 → Fin 1
s₆₅ₗ686 = (λ { fzero → fzero })

--   叶 687: 路径 (10, 9, 8, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ687 : Fin 2 → Fin 1
s₆₅ₗ687 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 688: 路径 (10, 9, 8, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ688 : Fin 1 → Fin 3 → Trit
A₆₅ₗ688 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ688 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ688 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ688 fzero fzero = refl
orth₆₅ₗ688 fzero (fsuc fzero) = refl
orth₆₅ₗ688 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ688 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ688 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ688 = line-bound≡ B₆₅ A₆₅ₗ688 9 refl

--   叶 689: 路径 (10, 9, 8, 6), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ689 : Fin 1 → Fin 3 → Trit
A₆₅ₗ689 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ689 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ689 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ689 fzero fzero = refl
orth₆₅ₗ689 fzero (fsuc fzero) = refl
orth₆₅ₗ689 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ689 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ689 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ689 = line-bound≡ B₆₅ A₆₅ₗ689 9 refl

--   叶 690: 路径 (10, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ690 : Fin 3 → Fin 1
s₆₅ₗ690 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 691: 路径 (10, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ691 : Fin 3 → Fin 1
s₆₅ₗ691 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 692: 路径 (10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ692 : Fin 3 → Fin 1
s₆₅ₗ692 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 693: 路径 (10, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ693 : Fin 3 → Fin 1
s₆₅ₗ693 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 694: 路径 (10, 9, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ694 : Fin 1 → Fin 1
s₆₅ₗ694 = (λ { fzero → fzero })

--   叶 695: 路径 (10, 9, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ695 : Fin 1 → Fin 1
s₆₅ₗ695 = (λ { fzero → fzero })

--   叶 696: 路径 (10, 9, 8, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ696 : Fin 3 → Fin 1
s₆₅ₗ696 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 697: 路径 (10, 9, 8, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ697 : Fin 3 → Fin 1
s₆₅ₗ697 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 698: 路径 (10, 9, 8, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ698 : Fin 3 → Fin 1
s₆₅ₗ698 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 699: 路径 (10, 9, 8, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ699 : Fin 3 → Fin 1
s₆₅ₗ699 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 700: 路径 (10, 9, 8, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ700 : Fin 1 → Fin 1
s₆₅ₗ700 = (λ { fzero → fzero })

--   叶 701: 路径 (10, 9, 8, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ701 : Fin 1 → Fin 1
s₆₅ₗ701 = (λ { fzero → fzero })

--   叶 702: 路径 (10, 9, 8, 7, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ702 : Fin 2 → Fin 1
s₆₅ₗ702 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 703: 路径 (10, 9, 8, 7, 5), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ703 : Fin 1 → Fin 3 → Trit
A₆₅ₗ703 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ703 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ703 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ703 fzero fzero = refl
orth₆₅ₗ703 fzero (fsuc fzero) = refl
orth₆₅ₗ703 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ703 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ703 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ703 = line-bound≡ B₆₅ A₆₅ₗ703 9 refl

--   叶 704: 路径 (10, 9, 8, 7, 6), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ704 : Fin 1 → Fin 3 → Trit
A₆₅ₗ704 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ704 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ704 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ704 fzero fzero = refl
orth₆₅ₗ704 fzero (fsuc fzero) = refl
orth₆₅ₗ704 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ704 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ704 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ704 = line-bound≡ B₆₅ A₆₅ₗ704 9 refl

--   叶 705: 路径 (10, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ705 : Fin 2 → Fin 1
s₆₅ₗ705 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 706: 路径 (10, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ706 : Fin 2 → Fin 1
s₆₅ₗ706 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 707: 路径 (10, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ707 : Fin 2 → Fin 1
s₆₅ₗ707 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 708: 路径 (10, 10), 选格 [0, 1], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₆₅ₗ708 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₅ₚ10 c k) ⊗ (ω₆₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ708 fzero fzero = refl
orth₆₅ₗ708 fzero (fsuc fzero) = refl
orth₆₅ₗ708 (fsuc fzero) fzero = refl
orth₆₅ₗ708 (fsuc fzero) (fsuc fzero) = refl

sub₆₅k₀t₁₀ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))
sub₆₅k₀t₁₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₆₅ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₅ₗ708 10 hyp₆₅ₚ10 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ707 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ706 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ705 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ704 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ704 9 hyp₆₅ₗ704 ≤-refl
              , leaf 1 3 A₆₅ₗ703 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ703 9 hyp₆₅ₗ703 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ702 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ701 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ700 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ699 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ698 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ697 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ696 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ695 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ694 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ693 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ692 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ691 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ690 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ689 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ689 9 hyp₆₅ₗ689 ≤-refl
           , leaf 1 3 A₆₅ₗ688 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ688 9 hyp₆₅ₗ688 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ687 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ686 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ685 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ684 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ683 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ682 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ681 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ680 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ679 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ677 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ676 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ675 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ674 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ673 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ672 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ672 9 hyp₆₅ₗ672 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ671 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ670 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ669 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ668 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ667 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ666 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ665 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ664 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ663 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ662 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ660 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ658 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ658 9 hyp₆₅ₗ658 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ657 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ656 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ655 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ652 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ650 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ649 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ647 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ645 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ644 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₆₅ₗ643 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ643 9 hyp₆₅ₗ643 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ642 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ641 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ640 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ639 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ638 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ637 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ636 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ635 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ634 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ632 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ631 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ630 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₆₅ₗ629 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ629 9 hyp₆₅ₗ629 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ628 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ627 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ626 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ625 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ624 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ623 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ622 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ621 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ620 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ618 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ617 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ616 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ615 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ614 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₆₅ₗ613 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ613 9 hyp₆₅ₗ613 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ612 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ611 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ610 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ609 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ608 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ607 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ606 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ605 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ604 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ603 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ602 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ600 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ599 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ598 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ597 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ596 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ595 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ593 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ592 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ591 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ590 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ589 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₆₅ₗ585 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ585 9 hyp₆₅ₗ585 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ584 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ583 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ582 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ581 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ579 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ578 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ577 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ576 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ575 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ573 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ572 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ570 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ569 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ568 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ566 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ565 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ564 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ563 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ562 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ561 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ558 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ557 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ556 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ555 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ554 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ553 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ552 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ551 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ550 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ549 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ548 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ547 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ546 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ545 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ544 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ543 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ541 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ540 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ539 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ538 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ537 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ536 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ535 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ534 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ533 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ531 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ530 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ529 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ528 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ527 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ526 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ525 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ523 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ522 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ521 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ520 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ519 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ518 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ515 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ514 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ513 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ512 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ508 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ507 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ506 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ505 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ504 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ501 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ500 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ499 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ498 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ497 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ495 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ494 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ493 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ492 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ491 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ490 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ489 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ486 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ485 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ484 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ483 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ482 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ479 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ478 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ477 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ476 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ475 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ473 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ472 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ471 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ470 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ465 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ464 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ463 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ462 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ459 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ458 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ457 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ456 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ455 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ454 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ453 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ452 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ451 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ450 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ449 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

