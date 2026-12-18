{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Entry286Data — 轨道 286（d = 4, 界 13）的「不存树」条目数据（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。
-- 校准计划 .zcode/plans/plan-calib-151-286.md 的步骤 2; 构造器是 NoTreeBuild.Build, 检查件是 CheckEntry286。
--
-- 数学背景
--   证书里的一条 backtracking 条目: 约束行 R（5 条）的零空间 V（d = 4）, 基 B, 候选 ω = V* 的 40 个射影方向（V 的坐标）。
--   型 = 证书叶子拾起的候选方向张成的子空间 U; 叶子的泛函 A 是 U 的零化子的基; Sel = 落在 U 里的候选; 界 hb。
--   这一条: 证书叶 26595 片, 压成 64 个型（e = 1 的 2 个; 界的分布 (e, hb) → 型数 {(1, 9): 2, (2, 9): 3, (2, 10): 5, (2, 11): 14, (3, 11): 18, (3, 12): 22}）; 目标轨道 [3, 13, 14, 15, 16, 43, 44, 46, 48, 53, 54, 55, 56, 60, 70, 72, 75, 78, 83, 85, 90, 93, 96, 97]; 有转置的块 9 个。
--   内核树应由构造器复原成 14880 个节点 / 26595 片叶子 / 最深 12（Python 模拟, 登记在 expected_readings.py; CheckEntry286 对账）。
--
-- 内核里对账的（R1–R7; 每条都是「表 ≡ 定义式在全部输入上的取值」, 由 refl 子句让内核归约核对）
--   R1 rows-orth    每条约束行与每个基张量的缩合 ≡ T₀
--   R2 basis-full   mm M Minv ≡ δc, M = [R; B] 的 9×9 堆叠矩阵 ⟹ B 张成 R 的零空间
--   R3 cov          每个非零向量都是某条候选的倍数
--   R4 eqA / eqB    每个块的坐标与逆, 对着库里的 B<目标>
--   R5+R6 sel-ok    Sel 恰等于被 A 零化的候选（多一个、少一个都拒）
--   R7 hyp          库定理 V<目标>-bound 的界原样带进来
--
-- 诚实边界
--   · 「R 就是证书里这条轨道的约束行」是外部事实, 由 Python 独立核对器对证书核对, 内核管不到。
--   · 只是 d = 4 的一条条目, 在库外; 不改进全空间的内核下界（仍是 11, M37）。
--   · 这是生成的数据, 不打算手读; 要读的话从 CheckEntry286 的定理往上走。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Entry286Data where

open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Product using (Σ; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₃; V₁₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₅; V₁₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₆; V₁₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy43GF3 using (B₄₃; V₄₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy44GF3 using (B₄₄; V₄₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₄₆; V₄₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₄₈; V₄₈-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₅₃; V₅₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₅₄; V₅₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy55GF3 using (B₅₅; V₅₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₅₆; V₅₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy60GF3 using (B₆₀; V₆₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy70GF3 using (B₇₀; V₇₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₇₂; V₇₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₇₅; V₇₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₇₈; V₇₈-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₈₃; V₈₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₈₅; V₈₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₉₀; V₉₀-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₉₃; V₉₃-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₉₆; V₉₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₉₇; V₉₇-bound)
open import MatN using (mmN)
open import NoTreeBuild using (orth?; tabEq)

--------------------------------------------------------------------------------
-- §1 条目: 约束行、基、候选、覆盖; R1 / R2 / R3
--------------------------------------------------------------------------------

-- 约束行（证书里这条轨道的 5 条约束; 行主序 3i + j）
R₂₈₆ : Fin 5 → Fin 9 → Trit
R₂₈₆ fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₂₈₆ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₂₈₆ (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₂₈₆ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₁ }

-- V 的基（约束行的零空间; lin3.nullspace 的基）
B₂₈₆ : Fin 4 → Mat₃
B₂₈₆ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero))))
B₂₈₆ (fsuc fzero) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))))
B₂₈₆ (fsuc (fsuc fzero)) i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
B₂₈₆ (fsuc (fsuc (fsuc fzero))) i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))

T₂₈₆ : Fin 4 → Pos 3 → Out 3 → Trit
T₂₈₆ = ix B₂₈₆

-- 40 条候选限制到 V 上的泛函（V 的坐标）
ω₂₈₆ : Fin 40 → Fin 4 → Trit
ω₂₈₆ fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
ω₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }

-- 基张量摊平成 9 维向量
flatB₂₈₆ : Fin 4 → Fin 9 → Trit
flatB₂₈₆ fzero fzero = B₂₈₆ fzero fzero fzero
flatB₂₈₆ fzero (fsuc fzero) = B₂₈₆ fzero fzero (fsuc fzero)
flatB₂₈₆ fzero (fsuc (fsuc fzero)) = B₂₈₆ fzero fzero (fsuc (fsuc fzero))
flatB₂₈₆ fzero (fsuc (fsuc (fsuc fzero))) = B₂₈₆ fzero (fsuc fzero) fzero
flatB₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = B₂₈₆ fzero (fsuc fzero) (fsuc fzero)
flatB₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₂₈₆ fzero (fsuc fzero) (fsuc (fsuc fzero))
flatB₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₂₈₆ fzero (fsuc (fsuc fzero)) fzero
flatB₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₂₈₆ fzero (fsuc (fsuc fzero)) (fsuc fzero)
flatB₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₂₈₆ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc fzero) fzero = B₂₈₆ (fsuc fzero) fzero fzero
flatB₂₈₆ (fsuc fzero) (fsuc fzero) = B₂₈₆ (fsuc fzero) fzero (fsuc fzero)
flatB₂₈₆ (fsuc fzero) (fsuc (fsuc fzero)) = B₂₈₆ (fsuc fzero) fzero (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = B₂₈₆ (fsuc fzero) (fsuc fzero) fzero
flatB₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₂₈₆ (fsuc fzero) (fsuc fzero) (fsuc fzero)
flatB₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₂₈₆ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₂₈₆ (fsuc fzero) (fsuc (fsuc fzero)) fzero
flatB₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₂₈₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₂₈₆ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc (fsuc fzero)) fzero = B₂₈₆ (fsuc (fsuc fzero)) fzero fzero
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc fzero) = B₂₈₆ (fsuc (fsuc fzero)) fzero (fsuc fzero)
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = B₂₈₆ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = B₂₈₆ (fsuc (fsuc fzero)) (fsuc fzero) fzero
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₂₈₆ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero)
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₂₈₆ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) fzero = B₂₈₆ (fsuc (fsuc (fsuc fzero))) fzero fzero
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero)
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero)
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero))
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))

-- R1: 每条约束行与每个基张量正交（20 条闭等式）
rows-orth₂₈₆ : ∀ t k → sumFin (λ q → R₂₈₆ t q ⊗ flatB₂₈₆ k q) ≡ T₀
rows-orth₂₈₆ fzero fzero = refl
rows-orth₂₈₆ fzero (fsuc fzero) = refl
rows-orth₂₈₆ fzero (fsuc (fsuc fzero)) = refl
rows-orth₂₈₆ fzero (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₂₈₆ (fsuc fzero) fzero = refl
rows-orth₂₈₆ (fsuc fzero) (fsuc fzero) = refl
rows-orth₂₈₆ (fsuc fzero) (fsuc (fsuc fzero)) = refl
rows-orth₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₂₈₆ (fsuc (fsuc fzero)) fzero = refl
rows-orth₂₈₆ (fsuc (fsuc fzero)) (fsuc fzero) = refl
rows-orth₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
rows-orth₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc fzero))) fzero = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
rows-orth₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl

-- 9×9 的堆叠矩阵 M = [R; B]（前 5 行是约束行, 后 4 行是基张量）与它的逆
M₂₈₆ : Fin 9 → Fin 9 → Trit
M₂₈₆ fzero q = R₂₈₆ fzero q
M₂₈₆ (fsuc fzero) q = R₂₈₆ (fsuc fzero) q
M₂₈₆ (fsuc (fsuc fzero)) q = R₂₈₆ (fsuc (fsuc fzero)) q
M₂₈₆ (fsuc (fsuc (fsuc fzero))) q = R₂₈₆ (fsuc (fsuc (fsuc fzero))) q
M₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) q = R₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) q
M₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) q = flatB₂₈₆ fzero q
M₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) q = flatB₂₈₆ (fsuc fzero) q
M₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) q = flatB₂₈₆ (fsuc (fsuc fzero)) q
M₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) q = flatB₂₈₆ (fsuc (fsuc (fsuc fzero))) q

Minv₂₈₆ : Fin 9 → Fin 9 → Trit
Minv₂₈₆ fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₂₈₆ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₂ }
Minv₂₈₆ (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₁ }
Minv₂₈₆ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₂ }
Minv₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₂ }
Minv₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₁ }
Minv₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₂ }
Minv₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }

-- R2: M·Minv ≡ I（81 条闭等式）⟹ 约束行的秩是 5、基张量线性无关、基张量落在零空间里 ⟹ 基张量张成零空间
basis-full₂₈₆ : ∀ p q → mmN 9 9 9 M₂₈₆ Minv₂₈₆ p q ≡ δc p q
basis-full₂₈₆ fzero fzero = refl
basis-full₂₈₆ fzero (fsuc fzero) = refl
basis-full₂₈₆ fzero (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ fzero (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc fzero) fzero = refl
basis-full₂₈₆ (fsuc fzero) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc fzero) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) fzero = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) fzero = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

-- R3: 覆盖表——80 个非零向量各自与哪条候选成比例
az₂₈₆ : ∀ (a : Fin 4 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → (a (fsuc (fsuc fzero))) ≡ T₀ → (a (fsuc (fsuc (fsuc fzero)))) ≡ T₀ → ∀ k → (a k) ≡ T₀
az₂₈₆ a e₀ e₁ e₂ e₃ fzero = e₀
az₂₈₆ a e₀ e₁ e₂ e₃ (fsuc fzero) = e₁
az₂₈₆ a e₀ e₁ e₂ e₃ (fsuc (fsuc fzero)) = e₂
az₂₈₆ a e₀ e₁ e₂ e₃ (fsuc (fsuc (fsuc fzero))) = e₃

go₂₈₆ : (a₀ : Trit) (a₁ : Trit) (a₂ : Trit) (a₃ : Trit) → ∀ (a : Fin 4 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ → (a (fsuc (fsuc fzero))) ≡ a₂ → (a (fsuc (fsuc (fsuc fzero)))) ≡ a₃ →
  Σ (Fin 4) (λ k → (a k) ≢ T₀) → Σ (Fin 40) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₂₈₆ i k))))
go₂₈₆ T₀ T₀ T₀ T₀ a e₀ e₁ e₂ e₃ (k , hk) = ⊥-elim (hk (az₂₈₆ a e₀ e₁ e₂ e₃ k))
go₂₈₆ T₀ T₀ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₀ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₀ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₀ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₀ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₀ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₀ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₀ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc fzero) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₁ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc fzero) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₀ T₂ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc fzero)) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₀ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₁ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₂ T₁ a e₀ e₁ e₂ e₃ _ = (fzero , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₁ T₂ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc fzero)) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₀ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₁ T₂ a e₀ e₁ e₂ e₃ _ = (fzero , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₁ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₂₈₆ T₂ T₂ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })

cov₂₈₆ : ∀ (a : Fin 4 → Trit) → Σ (Fin 4) (λ k → (a k) ≢ T₀) → Σ (Fin 40) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₂₈₆ i k))))
cov₂₈₆ a (k , hk) = go₂₈₆ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) (a (fsuc (fsuc (fsuc fzero)))) a refl refl refl refl (k , hk)

--------------------------------------------------------------------------------
-- §2 型（64 个; 次序 = 证书里首次出现的次序, 搜索按这个次序试）: 泛函 A、Sel、界 hb、假设 hyp; R4–R7
--------------------------------------------------------------------------------

--   型 0: rk = 1, e = 3, Sel = [0]（1 条）; 目标轨道 43（backtracking, 界 11）; 证书叶 7440 片
A₂₈₆t0 : Fin 3 → Fin 4 → Trit
A₂₈₆t0 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t0 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t0 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₃-bound。
L₂₈₆t0 : Mat₃
L₂₈₆t0 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t0 : Mat₃
R₂₈₆t0 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t0 : Mat₃
L̂₂₈₆t0 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t0 : Mat₃
R̂₂₈₆t0 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t0 : Fin 3 → Mat₃
C₂₈₆t0 k = (mm₃ L₂₈₆t0 (mm₃ (B₄₃ k) R₂₈₆t0))
eqA₂₈₆t0 : ∀ k i j → sumFin (λ l → (A₂₈₆t0 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t0 k i j)
eqA₂₈₆t0 fzero fzero fzero = refl
eqA₂₈₆t0 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t0 (C₂₈₆t0 k)) R̂₂₈₆t0) i j ≡ (B₄₃ k i j)
eqB₂₈₆t0 fzero fzero fzero = refl
eqB₂₈₆t0 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t0 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t0 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t0 {r} ρ = V₄₃-bound r (transport-mat C₂₈₆t0 L̂₂₈₆t0 R̂₂₈₆t0 B₄₃ eqB₂₈₆t0 (to-basis C₂₈₆t0 (leaf-coef B₂₈₆ A₂₈₆t0 C₂₈₆t0 eqA₂₈₆t0 ρ)))

--   型 1: rk = 1, e = 3, Sel = [1]（1 条）; 目标轨道 44（backtracking, 界 11）; 证书叶 3720 片
A₂₈₆t1 : Fin 3 → Fin 4 → Trit
A₂₈₆t1 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t1 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t1 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₄-bound。
L₂₈₆t1 : Mat₃
L₂₈₆t1 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t1 : Mat₃
R₂₈₆t1 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₂₈₆t1 : Mat₃
L̂₂₈₆t1 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t1 : Mat₃
R̂₂₈₆t1 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t1 : Fin 3 → Mat₃
C₂₈₆t1 k = (mm₃ L₂₈₆t1 (mm₃ (B₄₄ k) R₂₈₆t1))
eqA₂₈₆t1 : ∀ k i j → sumFin (λ l → (A₂₈₆t1 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t1 k i j)
eqA₂₈₆t1 fzero fzero fzero = refl
eqA₂₈₆t1 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t1 (C₂₈₆t1 k)) R̂₂₈₆t1) i j ≡ (B₄₄ k i j)
eqB₂₈₆t1 fzero fzero fzero = refl
eqB₂₈₆t1 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t1 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t1 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t1 {r} ρ = V₄₄-bound r (transport-mat C₂₈₆t1 L̂₂₈₆t1 R̂₂₈₆t1 B₄₄ eqB₂₈₆t1 (to-basis C₂₈₆t1 (leaf-coef B₂₈₆ A₂₈₆t1 C₂₈₆t1 eqA₂₈₆t1 ρ)))

--   型 2: rk = 1, e = 3, Sel = [2]（1 条）; 目标轨道 55（backtracking, 界 12）; 证书叶 3720 片
A₂₈₆t2 : Fin 3 → Fin 4 → Trit
A₂₈₆t2 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t2 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t2 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₅-bound。
L₂₈₆t2 : Mat₃
L₂₈₆t2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t2 : Mat₃
R₂₈₆t2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t2 : Mat₃
L̂₂₈₆t2 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t2 : Mat₃
R̂₂₈₆t2 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t2 : Fin 3 → Mat₃
C₂₈₆t2 k = (mm₃ L₂₈₆t2 (mm₃ (B₅₅ k) R₂₈₆t2))
eqA₂₈₆t2 : ∀ k i j → sumFin (λ l → (A₂₈₆t2 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t2 k i j)
eqA₂₈₆t2 fzero fzero fzero = refl
eqA₂₈₆t2 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t2 (C₂₈₆t2 k)) R̂₂₈₆t2) i j ≡ (B₅₅ k i j)
eqB₂₈₆t2 fzero fzero fzero = refl
eqB₂₈₆t2 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t2 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t2 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t2 {r} ρ = V₅₅-bound r (transport-mat C₂₈₆t2 L̂₂₈₆t2 R̂₂₈₆t2 B₅₅ eqB₂₈₆t2 (to-basis C₂₈₆t2 (leaf-coef B₂₈₆ A₂₈₆t2 C₂₈₆t2 eqA₂₈₆t2 ρ)))

--   型 3: rk = 1, e = 3, Sel = [3]（1 条）; 目标轨道 53（degenerate, 界 11）; 证书叶 1064 片
A₂₈₆t3 : Fin 3 → Fin 4 → Trit
A₂₈₆t3 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t3 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t3 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₃-bound。
L₂₈₆t3 : Mat₃
L₂₈₆t3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t3 : Mat₃
R₂₈₆t3 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t3 : Mat₃
L̂₂₈₆t3 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t3 : Mat₃
R̂₂₈₆t3 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t3 : Fin 3 → Mat₃
C₂₈₆t3 k = (mm₃ L₂₈₆t3 (mm₃ (B₅₃ k) R₂₈₆t3))
eqA₂₈₆t3 : ∀ k i j → sumFin (λ l → (A₂₈₆t3 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t3 k i j)
eqA₂₈₆t3 fzero fzero fzero = refl
eqA₂₈₆t3 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t3 (C₂₈₆t3 k)) R̂₂₈₆t3) i j ≡ (B₅₃ k i j)
eqB₂₈₆t3 fzero fzero fzero = refl
eqB₂₈₆t3 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t3 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t3 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t3 {r} ρ = V₅₃-bound r (transport-mat C₂₈₆t3 L̂₂₈₆t3 R̂₂₈₆t3 B₅₃ eqB₂₈₆t3 (to-basis C₂₈₆t3 (leaf-coef B₂₈₆ A₂₈₆t3 C₂₈₆t3 eqA₂₈₆t3 ρ)))

--   型 4: rk = 1, e = 3, Sel = [4]（1 条）; 目标轨道 43（backtracking, 界 11）; 证书叶 1328 片
A₂₈₆t4 : Fin 3 → Fin 4 → Trit
A₂₈₆t4 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t4 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t4 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₃-bound。
L₂₈₆t4 : Mat₃
L₂₈₆t4 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t4 : Mat₃
R₂₈₆t4 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t4 : Mat₃
L̂₂₈₆t4 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t4 : Mat₃
R̂₂₈₆t4 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t4 : Fin 3 → Mat₃
C₂₈₆t4 k = (mm₃ L₂₈₆t4 (mm₃ (B₄₃ k) R₂₈₆t4))
eqA₂₈₆t4 : ∀ k i j → sumFin (λ l → (A₂₈₆t4 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t4 k i j)
eqA₂₈₆t4 fzero fzero fzero = refl
eqA₂₈₆t4 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t4 (C₂₈₆t4 k)) R̂₂₈₆t4) i j ≡ (B₄₃ k i j)
eqB₂₈₆t4 fzero fzero fzero = refl
eqB₂₈₆t4 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t4 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t4 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t4 {r} ρ = V₄₃-bound r (transport-mat C₂₈₆t4 L̂₂₈₆t4 R̂₂₈₆t4 B₄₃ eqB₂₈₆t4 (to-basis C₂₈₆t4 (leaf-coef B₂₈₆ A₂₈₆t4 C₂₈₆t4 eqA₂₈₆t4 ρ)))

--   型 5: rk = 1, e = 3, Sel = [5]（1 条）; 目标轨道 46（degenerate, 界 11）; 证书叶 344 片
A₂₈₆t5 : Fin 3 → Fin 4 → Trit
A₂₈₆t5 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t5 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t5 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₆-bound。
L₂₈₆t5 : Mat₃
L₂₈₆t5 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t5 : Mat₃
R₂₈₆t5 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t5 : Mat₃
L̂₂₈₆t5 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t5 : Mat₃
R̂₂₈₆t5 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t5 : Fin 3 → Mat₃
C₂₈₆t5 k = (mm₃ L₂₈₆t5 (mm₃ (B₄₆ k) R₂₈₆t5))
eqA₂₈₆t5 : ∀ k i j → sumFin (λ l → (A₂₈₆t5 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t5 k i j)
eqA₂₈₆t5 fzero fzero fzero = refl
eqA₂₈₆t5 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t5 (C₂₈₆t5 k)) R̂₂₈₆t5) i j ≡ (B₄₆ k i j)
eqB₂₈₆t5 fzero fzero fzero = refl
eqB₂₈₆t5 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t5 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t5 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t5 {r} ρ = V₄₆-bound r (transport-mat C₂₈₆t5 L̂₂₈₆t5 R̂₂₈₆t5 B₄₆ eqB₂₈₆t5 (to-basis C₂₈₆t5 (leaf-coef B₂₈₆ A₂₈₆t5 C₂₈₆t5 eqA₂₈₆t5 ρ)))

--   型 6: rk = 1, e = 3, Sel = [6]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 240 片
A₂₈₆t6 : Fin 3 → Fin 4 → Trit
A₂₈₆t6 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t6 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t6 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₂₈₆t6 : Mat₃
L₂₈₆t6 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t6 : Mat₃
R₂₈₆t6 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t6 : Mat₃
L̂₂₈₆t6 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t6 : Mat₃
R̂₂₈₆t6 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t6 : Fin 3 → Mat₃
C₂₈₆t6 k = (mm₃ L₂₈₆t6 (mm₃ (B₅₄ k) R₂₈₆t6))
eqA₂₈₆t6 : ∀ k i j → sumFin (λ l → (A₂₈₆t6 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t6 k i j)
eqA₂₈₆t6 fzero fzero fzero = refl
eqA₂₈₆t6 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t6 (C₂₈₆t6 k)) R̂₂₈₆t6) i j ≡ (B₅₄ k i j)
eqB₂₈₆t6 fzero fzero fzero = refl
eqB₂₈₆t6 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t6 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t6 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t6 {r} ρ = V₅₄-bound r (transport-mat C₂₈₆t6 L̂₂₈₆t6 R̂₂₈₆t6 B₅₄ eqB₂₈₆t6 (to-basis C₂₈₆t6 (leaf-coef B₂₈₆ A₂₈₆t6 C₂₈₆t6 eqA₂₈₆t6 ρ)))

--   型 7: rk = 1, e = 3, Sel = [7]（1 条）; 目标轨道 55（backtracking, 界 12）; 证书叶 744 片
A₂₈₆t7 : Fin 3 → Fin 4 → Trit
A₂₈₆t7 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t7 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t7 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₅-bound。
L₂₈₆t7 : Mat₃
L₂₈₆t7 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t7 : Mat₃
R₂₈₆t7 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t7 : Mat₃
L̂₂₈₆t7 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t7 : Mat₃
R̂₂₈₆t7 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t7 : Fin 3 → Mat₃
C₂₈₆t7 k = (mm₃ L₂₈₆t7 (mm₃ (B₅₅ k) R₂₈₆t7))
eqA₂₈₆t7 : ∀ k i j → sumFin (λ l → (A₂₈₆t7 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t7 k i j)
eqA₂₈₆t7 fzero fzero fzero = refl
eqA₂₈₆t7 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t7 (C₂₈₆t7 k)) R̂₂₈₆t7) i j ≡ (B₅₅ k i j)
eqB₂₈₆t7 fzero fzero fzero = refl
eqB₂₈₆t7 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t7 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t7 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t7 {r} ρ = V₅₅-bound r (transport-mat C₂₈₆t7 L̂₂₈₆t7 R̂₂₈₆t7 B₅₅ eqB₂₈₆t7 (to-basis C₂₈₆t7 (leaf-coef B₂₈₆ A₂₈₆t7 C₂₈₆t7 eqA₂₈₆t7 ρ)))

--   型 8: rk = 1, e = 3, Sel = [8]（1 条）; 目标轨道 60（backtracking, 界 12）; 证书叶 744 片
A₂₈₆t8 : Fin 3 → Fin 4 → Trit
A₂₈₆t8 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t8 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t8 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₀-bound。
L₂₈₆t8 : Mat₃
L₂₈₆t8 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t8 : Mat₃
R₂₈₆t8 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t8 : Mat₃
L̂₂₈₆t8 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₂₈₆t8 : Mat₃
R̂₂₈₆t8 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₂₈₆t8 : Fin 3 → Mat₃
C₂₈₆t8 k = (mm₃ L₂₈₆t8 (mm₃ (B₆₀ k) R₂₈₆t8))
eqA₂₈₆t8 : ∀ k i j → sumFin (λ l → (A₂₈₆t8 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t8 k i j)
eqA₂₈₆t8 fzero fzero fzero = refl
eqA₂₈₆t8 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t8 (C₂₈₆t8 k)) R̂₂₈₆t8) i j ≡ (B₆₀ k i j)
eqB₂₈₆t8 fzero fzero fzero = refl
eqB₂₈₆t8 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t8 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t8 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t8 {r} ρ = V₆₀-bound r (transport-mat C₂₈₆t8 L̂₂₈₆t8 R̂₂₈₆t8 B₆₀ eqB₂₈₆t8 (to-basis C₂₈₆t8 (leaf-coef B₂₈₆ A₂₈₆t8 C₂₈₆t8 eqA₂₈₆t8 ρ)))

--   型 9: rk = 1, e = 3, Sel = [9]（1 条）; 目标轨道 78（degenerate, 界 12）; 证书叶 744 片
A₂₈₆t9 : Fin 3 → Fin 4 → Trit
A₂₈₆t9 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t9 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t9 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₈-bound。
L₂₈₆t9 : Mat₃
L₂₈₆t9 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t9 : Mat₃
R₂₈₆t9 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t9 : Mat₃
L̂₂₈₆t9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t9 : Mat₃
R̂₂₈₆t9 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t9 : Fin 3 → Mat₃
C₂₈₆t9 k = (mm₃ L₂₈₆t9 (mm₃ (B₇₈ k) R₂₈₆t9))
eqA₂₈₆t9 : ∀ k i j → sumFin (λ l → (A₂₈₆t9 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t9 k i j)
eqA₂₈₆t9 fzero fzero fzero = refl
eqA₂₈₆t9 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t9 (C₂₈₆t9 k)) R̂₂₈₆t9) i j ≡ (B₇₈ k i j)
eqB₂₈₆t9 fzero fzero fzero = refl
eqB₂₈₆t9 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t9 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t9 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t9 {r} ρ = V₇₈-bound r (transport-mat C₂₈₆t9 L̂₂₈₆t9 R̂₂₈₆t9 B₇₈ eqB₂₈₆t9 (to-basis C₂₈₆t9 (leaf-coef B₂₈₆ A₂₈₆t9 C₂₈₆t9 eqA₂₈₆t9 ρ)))

--   型 10: rk = 1, e = 3, Sel = [10]（1 条）; 目标轨道 53（degenerate, 界 11）; 证书叶 216 片
A₂₈₆t10 : Fin 3 → Fin 4 → Trit
A₂₈₆t10 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t10 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t10 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₃-bound。
L₂₈₆t10 : Mat₃
L₂₈₆t10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t10 : Mat₃
R₂₈₆t10 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t10 : Mat₃
L̂₂₈₆t10 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t10 : Mat₃
R̂₂₈₆t10 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t10 : Fin 3 → Mat₃
C₂₈₆t10 k = (mm₃ L₂₈₆t10 (mm₃ (B₅₃ k) R₂₈₆t10))
eqA₂₈₆t10 : ∀ k i j → sumFin (λ l → (A₂₈₆t10 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t10 k i j)
eqA₂₈₆t10 fzero fzero fzero = refl
eqA₂₈₆t10 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t10 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t10 (C₂₈₆t10 k)) R̂₂₈₆t10) i j ≡ (B₅₃ k i j)
eqB₂₈₆t10 fzero fzero fzero = refl
eqB₂₈₆t10 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t10 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t10 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t10 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t10 {r} ρ = V₅₃-bound r (transport-mat C₂₈₆t10 L̂₂₈₆t10 R̂₂₈₆t10 B₅₃ eqB₂₈₆t10 (to-basis C₂₈₆t10 (leaf-coef B₂₈₆ A₂₈₆t10 C₂₈₆t10 eqA₂₈₆t10 ρ)))

--   型 11: rk = 1, e = 3, Sel = [11]（1 条）; 目标轨道 75（degenerate, 界 12）; 证书叶 528 片
A₂₈₆t11 : Fin 3 → Fin 4 → Trit
A₂₈₆t11 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t11 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t11 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₅-bound。
L₂₈₆t11 : Mat₃
L₂₈₆t11 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t11 : Mat₃
R₂₈₆t11 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t11 : Mat₃
L̂₂₈₆t11 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t11 : Mat₃
R̂₂₈₆t11 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t11 : Fin 3 → Mat₃
C₂₈₆t11 k = (mm₃ L₂₈₆t11 (mm₃ (B₇₅ k) R₂₈₆t11))
eqA₂₈₆t11 : ∀ k i j → sumFin (λ l → (A₂₈₆t11 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t11 k i j)
eqA₂₈₆t11 fzero fzero fzero = refl
eqA₂₈₆t11 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t11 (C₂₈₆t11 k)) R̂₂₈₆t11) i j ≡ (B₇₅ k i j)
eqB₂₈₆t11 fzero fzero fzero = refl
eqB₂₈₆t11 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t11 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t11 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t11 {r} ρ = V₇₅-bound r (transport-mat C₂₈₆t11 L̂₂₈₆t11 R̂₂₈₆t11 B₇₅ eqB₂₈₆t11 (to-basis C₂₈₆t11 (leaf-coef B₂₈₆ A₂₈₆t11 C₂₈₆t11 eqA₂₈₆t11 ρ)))

--   型 12: rk = 1, e = 3, Sel = [12]（1 条）; 目标轨道 78（degenerate, 界 12）; 证书叶 528 片
A₂₈₆t12 : Fin 3 → Fin 4 → Trit
A₂₈₆t12 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t12 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t12 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₈-bound。
L₂₈₆t12 : Mat₃
L₂₈₆t12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t12 : Mat₃
R₂₈₆t12 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t12 : Mat₃
L̂₂₈₆t12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t12 : Mat₃
R̂₂₈₆t12 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t12 : Fin 3 → Mat₃
C₂₈₆t12 k = (mm₃ L₂₈₆t12 (mm₃ (B₇₈ k) R₂₈₆t12))
eqA₂₈₆t12 : ∀ k i j → sumFin (λ l → (A₂₈₆t12 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t12 k i j)
eqA₂₈₆t12 fzero fzero fzero = refl
eqA₂₈₆t12 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t12 (C₂₈₆t12 k)) R̂₂₈₆t12) i j ≡ (B₇₈ k i j)
eqB₂₈₆t12 fzero fzero fzero = refl
eqB₂₈₆t12 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t12 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t12 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t12 {r} ρ = V₇₈-bound r (transport-mat C₂₈₆t12 L̂₂₈₆t12 R̂₂₈₆t12 B₇₈ eqB₂₈₆t12 (to-basis C₂₈₆t12 (leaf-coef B₂₈₆ A₂₈₆t12 C₂₈₆t12 eqA₂₈₆t12 ρ)))

--   型 13: rk = 1, e = 3, Sel = [13]（1 条）; 目标轨道 44（backtracking, 界 11）; 证书叶 264 片
A₂₈₆t13 : Fin 3 → Fin 4 → Trit
A₂₈₆t13 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t13 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t13 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₄-bound。
L₂₈₆t13 : Mat₃
L₂₈₆t13 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t13 : Mat₃
R₂₈₆t13 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₂₈₆t13 : Mat₃
L̂₂₈₆t13 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t13 : Mat₃
R̂₂₈₆t13 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t13 : Fin 3 → Mat₃
C₂₈₆t13 k = (tr₃ (mm₃ L₂₈₆t13 (mm₃ (B₄₄ k) R₂₈₆t13)))
eqA₂₈₆t13 : ∀ k i j → sumFin (λ l → (A₂₈₆t13 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t13 k i j)
eqA₂₈₆t13 fzero fzero fzero = refl
eqA₂₈₆t13 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t13 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t13 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t13 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t13 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t13 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t13 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t13 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t13 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t13 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t13 (tr₃ (C₂₈₆t13 k))) R̂₂₈₆t13) i j ≡ (B₄₄ k i j)
eqB₂₈₆t13 fzero fzero fzero = refl
eqB₂₈₆t13 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t13 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t13 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t13 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t13 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t13 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t13 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t13 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t13 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t13 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t13 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t13 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t13 {r} ρ = V₄₄-bound r (transport-matᵀ C₂₈₆t13 L̂₂₈₆t13 R̂₂₈₆t13 B₄₄ eqB₂₈₆t13 (to-basis C₂₈₆t13 (leaf-coef B₂₈₆ A₂₈₆t13 C₂₈₆t13 eqA₂₈₆t13 ρ)))

--   型 14: rk = 1, e = 3, Sel = [14]（1 条）; 目标轨道 55（backtracking, 界 12）; 证书叶 264 片
A₂₈₆t14 : Fin 3 → Fin 4 → Trit
A₂₈₆t14 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t14 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t14 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₅-bound。
L₂₈₆t14 : Mat₃
L₂₈₆t14 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t14 : Mat₃
R₂₈₆t14 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t14 : Mat₃
L̂₂₈₆t14 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t14 : Mat₃
R̂₂₈₆t14 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t14 : Fin 3 → Mat₃
C₂₈₆t14 k = (tr₃ (mm₃ L₂₈₆t14 (mm₃ (B₅₅ k) R₂₈₆t14)))
eqA₂₈₆t14 : ∀ k i j → sumFin (λ l → (A₂₈₆t14 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t14 k i j)
eqA₂₈₆t14 fzero fzero fzero = refl
eqA₂₈₆t14 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t14 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t14 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t14 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t14 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t14 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t14 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t14 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t14 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t14 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t14 (tr₃ (C₂₈₆t14 k))) R̂₂₈₆t14) i j ≡ (B₅₅ k i j)
eqB₂₈₆t14 fzero fzero fzero = refl
eqB₂₈₆t14 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t14 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t14 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t14 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t14 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t14 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t14 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t14 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t14 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t14 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t14 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t14 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t14 {r} ρ = V₅₅-bound r (transport-matᵀ C₂₈₆t14 L̂₂₈₆t14 R̂₂₈₆t14 B₅₅ eqB₂₈₆t14 (to-basis C₂₈₆t14 (leaf-coef B₂₈₆ A₂₈₆t14 C₂₈₆t14 eqA₂₈₆t14 ρ)))

--   型 15: rk = 2, e = 2, Sel = [3, 15, 17, 19]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 987 片
A₂₈₆t15 : Fin 2 → Fin 4 → Trit
A₂₈₆t15 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t15 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t15 : Mat₃
L₂₈₆t15 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t15 : Mat₃
R₂₈₆t15 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t15 : Mat₃
L̂₂₈₆t15 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t15 : Mat₃
R̂₂₈₆t15 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t15 : Fin 2 → Mat₃
C₂₈₆t15 k = (mm₃ L₂₈₆t15 (mm₃ (B₁₆ k) R₂₈₆t15))
eqA₂₈₆t15 : ∀ k i j → sumFin (λ l → (A₂₈₆t15 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t15 k i j)
eqA₂₈₆t15 fzero fzero fzero = refl
eqA₂₈₆t15 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t15 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t15 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t15 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t15 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t15 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t15 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t15 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t15 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t15 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t15 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t15 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t15 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t15 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t15 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t15 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t15 (C₂₈₆t15 k)) R̂₂₈₆t15) i j ≡ (B₁₆ k i j)
eqB₂₈₆t15 fzero fzero fzero = refl
eqB₂₈₆t15 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t15 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t15 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t15 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t15 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t15 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t15 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t15 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t15 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t15 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t15 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t15 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t15 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t15 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t15 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t15 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t15 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t15 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t15 L̂₂₈₆t15 R̂₂₈₆t15 B₁₆ eqB₂₈₆t15 (to-basis C₂₈₆t15 (leaf-coef B₂₈₆ A₂₈₆t15 C₂₈₆t15 eqA₂₈₆t15 ρ)))

--   型 16: rk = 1, e = 3, Sel = [15]（1 条）; 目标轨道 53（degenerate, 界 11）; 证书叶 104 片
A₂₈₆t16 : Fin 3 → Fin 4 → Trit
A₂₈₆t16 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t16 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t16 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₃-bound。
L₂₈₆t16 : Mat₃
L₂₈₆t16 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t16 : Mat₃
R₂₈₆t16 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t16 : Mat₃
L̂₂₈₆t16 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t16 : Mat₃
R̂₂₈₆t16 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t16 : Fin 3 → Mat₃
C₂₈₆t16 k = (tr₃ (mm₃ L₂₈₆t16 (mm₃ (B₅₃ k) R₂₈₆t16)))
eqA₂₈₆t16 : ∀ k i j → sumFin (λ l → (A₂₈₆t16 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t16 k i j)
eqA₂₈₆t16 fzero fzero fzero = refl
eqA₂₈₆t16 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t16 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t16 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t16 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t16 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t16 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t16 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t16 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t16 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t16 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t16 (tr₃ (C₂₈₆t16 k))) R̂₂₈₆t16) i j ≡ (B₅₃ k i j)
eqB₂₈₆t16 fzero fzero fzero = refl
eqB₂₈₆t16 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t16 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t16 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t16 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t16 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t16 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t16 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t16 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t16 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t16 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t16 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t16 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t16 {r} ρ = V₅₃-bound r (transport-matᵀ C₂₈₆t16 L̂₂₈₆t16 R̂₂₈₆t16 B₅₃ eqB₂₈₆t16 (to-basis C₂₈₆t16 (leaf-coef B₂₈₆ A₂₈₆t16 C₂₈₆t16 eqA₂₈₆t16 ρ)))

--   型 17: rk = 1, e = 3, Sel = [16]（1 条）; 目标轨道 70（backtracking, 界 12）; 证书叶 160 片
A₂₈₆t17 : Fin 3 → Fin 4 → Trit
A₂₈₆t17 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t17 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t17 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₀-bound。
L₂₈₆t17 : Mat₃
L₂₈₆t17 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t17 : Mat₃
R₂₈₆t17 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t17 : Mat₃
L̂₂₈₆t17 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t17 : Mat₃
R̂₂₈₆t17 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t17 : Fin 3 → Mat₃
C₂₈₆t17 k = (mm₃ L₂₈₆t17 (mm₃ (B₇₀ k) R₂₈₆t17))
eqA₂₈₆t17 : ∀ k i j → sumFin (λ l → (A₂₈₆t17 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t17 k i j)
eqA₂₈₆t17 fzero fzero fzero = refl
eqA₂₈₆t17 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t17 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t17 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t17 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t17 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t17 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t17 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t17 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t17 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t17 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t17 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t17 (C₂₈₆t17 k)) R̂₂₈₆t17) i j ≡ (B₇₀ k i j)
eqB₂₈₆t17 fzero fzero fzero = refl
eqB₂₈₆t17 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t17 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t17 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t17 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t17 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t17 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t17 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t17 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t17 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t17 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t17 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t17 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t17 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t17 {r} ρ = V₇₀-bound r (transport-mat C₂₈₆t17 L̂₂₈₆t17 R̂₂₈₆t17 B₇₀ eqB₂₈₆t17 (to-basis C₂₈₆t17 (leaf-coef B₂₈₆ A₂₈₆t17 C₂₈₆t17 eqA₂₈₆t17 ρ)))

--   型 18: rk = 1, e = 3, Sel = [17]（1 条）; 目标轨道 85（degenerate, 界 12）; 证书叶 160 片
A₂₈₆t18 : Fin 3 → Fin 4 → Trit
A₂₈₆t18 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t18 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t18 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₈₅-bound。
L₂₈₆t18 : Mat₃
L₂₈₆t18 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t18 : Mat₃
R₂₈₆t18 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₂₈₆t18 : Mat₃
L̂₂₈₆t18 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t18 : Mat₃
R̂₂₈₆t18 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t18 : Fin 3 → Mat₃
C₂₈₆t18 k = (mm₃ L₂₈₆t18 (mm₃ (B₈₅ k) R₂₈₆t18))
eqA₂₈₆t18 : ∀ k i j → sumFin (λ l → (A₂₈₆t18 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t18 k i j)
eqA₂₈₆t18 fzero fzero fzero = refl
eqA₂₈₆t18 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t18 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t18 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t18 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t18 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t18 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t18 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t18 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t18 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t18 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t18 (C₂₈₆t18 k)) R̂₂₈₆t18) i j ≡ (B₈₅ k i j)
eqB₂₈₆t18 fzero fzero fzero = refl
eqB₂₈₆t18 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t18 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t18 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t18 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t18 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t18 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t18 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t18 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t18 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t18 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t18 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t18 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t18 {r} ρ = V₈₅-bound r (transport-mat C₂₈₆t18 L̂₂₈₆t18 R̂₂₈₆t18 B₈₅ eqB₂₈₆t18 (to-basis C₂₈₆t18 (leaf-coef B₂₈₆ A₂₈₆t18 C₂₈₆t18 eqA₂₈₆t18 ρ)))

--   型 19: rk = 2, e = 2, Sel = [5, 18, 25, 35]（4 条）; 目标轨道 13（backtracking, 界 11）; 证书叶 247 片
A₂₈₆t19 : Fin 2 → Fin 4 → Trit
A₂₈₆t19 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t19 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₃-bound。
L₂₈₆t19 : Mat₃
L₂₈₆t19 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t19 : Mat₃
R₂₈₆t19 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t19 : Mat₃
L̂₂₈₆t19 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t19 : Mat₃
R̂₂₈₆t19 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t19 : Fin 2 → Mat₃
C₂₈₆t19 k = (mm₃ L₂₈₆t19 (mm₃ (B₁₃ k) R₂₈₆t19))
eqA₂₈₆t19 : ∀ k i j → sumFin (λ l → (A₂₈₆t19 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t19 k i j)
eqA₂₈₆t19 fzero fzero fzero = refl
eqA₂₈₆t19 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t19 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t19 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t19 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t19 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t19 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t19 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t19 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t19 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t19 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t19 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t19 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t19 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t19 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t19 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t19 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t19 (C₂₈₆t19 k)) R̂₂₈₆t19) i j ≡ (B₁₃ k i j)
eqB₂₈₆t19 fzero fzero fzero = refl
eqB₂₈₆t19 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t19 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t19 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t19 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t19 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t19 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t19 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t19 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t19 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t19 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t19 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t19 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t19 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t19 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t19 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t19 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t19 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t19 {r} ρ = V₁₃-bound r (transport-mat C₂₈₆t19 L̂₂₈₆t19 R̂₂₈₆t19 B₁₃ eqB₂₈₆t19 (to-basis C₂₈₆t19 (leaf-coef B₂₈₆ A₂₈₆t19 C₂₈₆t19 eqA₂₈₆t19 ρ)))

--   型 20: rk = 1, e = 3, Sel = [18]（1 条）; 目标轨道 96（degenerate, 界 11）; 证书叶 48 片
A₂₈₆t20 : Fin 3 → Fin 4 → Trit
A₂₈₆t20 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t20 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t20 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₆-bound。
L₂₈₆t20 : Mat₃
L₂₈₆t20 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t20 : Mat₃
R₂₈₆t20 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t20 : Mat₃
L̂₂₈₆t20 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t20 : Mat₃
R̂₂₈₆t20 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t20 : Fin 3 → Mat₃
C₂₈₆t20 k = (mm₃ L₂₈₆t20 (mm₃ (B₉₆ k) R₂₈₆t20))
eqA₂₈₆t20 : ∀ k i j → sumFin (λ l → (A₂₈₆t20 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t20 k i j)
eqA₂₈₆t20 fzero fzero fzero = refl
eqA₂₈₆t20 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t20 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t20 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t20 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t20 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t20 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t20 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t20 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t20 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t20 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t20 (C₂₈₆t20 k)) R̂₂₈₆t20) i j ≡ (B₉₆ k i j)
eqB₂₈₆t20 fzero fzero fzero = refl
eqB₂₈₆t20 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t20 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t20 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t20 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t20 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t20 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t20 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t20 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t20 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t20 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t20 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t20 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t20 {r} ρ = V₉₆-bound r (transport-mat C₂₈₆t20 L̂₂₈₆t20 R̂₂₈₆t20 B₉₆ eqB₂₈₆t20 (to-basis C₂₈₆t20 (leaf-coef B₂₈₆ A₂₈₆t20 C₂₈₆t20 eqA₂₈₆t20 ρ)))

--   型 21: rk = 1, e = 3, Sel = [19]（1 条）; 目标轨道 83（degenerate, 界 12）; 证书叶 112 片
A₂₈₆t21 : Fin 3 → Fin 4 → Trit
A₂₈₆t21 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t21 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t21 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₈₃-bound。
L₂₈₆t21 : Mat₃
L₂₈₆t21 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t21 : Mat₃
R₂₈₆t21 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t21 : Mat₃
L̂₂₈₆t21 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t21 : Mat₃
R̂₂₈₆t21 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t21 : Fin 3 → Mat₃
C₂₈₆t21 k = (mm₃ L₂₈₆t21 (mm₃ (B₈₃ k) R₂₈₆t21))
eqA₂₈₆t21 : ∀ k i j → sumFin (λ l → (A₂₈₆t21 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t21 k i j)
eqA₂₈₆t21 fzero fzero fzero = refl
eqA₂₈₆t21 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t21 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t21 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t21 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t21 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t21 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t21 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t21 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t21 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t21 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t21 (C₂₈₆t21 k)) R̂₂₈₆t21) i j ≡ (B₈₃ k i j)
eqB₂₈₆t21 fzero fzero fzero = refl
eqB₂₈₆t21 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t21 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t21 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t21 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t21 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t21 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t21 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t21 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t21 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t21 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t21 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t21 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t21 {r} ρ = V₈₃-bound r (transport-mat C₂₈₆t21 L̂₂₈₆t21 R̂₂₈₆t21 B₈₃ eqB₂₈₆t21 (to-basis C₂₈₆t21 (leaf-coef B₂₈₆ A₂₈₆t21 C₂₈₆t21 eqA₂₈₆t21 ρ)))

--   型 22: rk = 1, e = 3, Sel = [20]（1 条）; 目标轨道 93（degenerate, 界 12）; 证书叶 112 片
A₂₈₆t22 : Fin 3 → Fin 4 → Trit
A₂₈₆t22 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t22 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t22 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₃-bound。
L₂₈₆t22 : Mat₃
L₂₈₆t22 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t22 : Mat₃
R₂₈₆t22 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t22 : Mat₃
L̂₂₈₆t22 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t22 : Mat₃
R̂₂₈₆t22 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t22 : Fin 3 → Mat₃
C₂₈₆t22 k = (mm₃ L₂₈₆t22 (mm₃ (B₉₃ k) R₂₈₆t22))
eqA₂₈₆t22 : ∀ k i j → sumFin (λ l → (A₂₈₆t22 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t22 k i j)
eqA₂₈₆t22 fzero fzero fzero = refl
eqA₂₈₆t22 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t22 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t22 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t22 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t22 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t22 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t22 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t22 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t22 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t22 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t22 (C₂₈₆t22 k)) R̂₂₈₆t22) i j ≡ (B₉₃ k i j)
eqB₂₈₆t22 fzero fzero fzero = refl
eqB₂₈₆t22 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t22 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t22 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t22 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t22 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t22 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t22 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t22 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t22 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t22 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t22 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t22 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t22 {r} ρ = V₉₃-bound r (transport-mat C₂₈₆t22 L̂₂₈₆t22 R̂₂₈₆t22 B₉₃ eqB₂₈₆t22 (to-basis C₂₈₆t22 (leaf-coef B₂₈₆ A₂₈₆t22 C₂₈₆t22 eqA₂₈₆t22 ρ)))

--   型 23: rk = 1, e = 3, Sel = [21]（1 条）; 目标轨道 93（degenerate, 界 12）; 证书叶 112 片
A₂₈₆t23 : Fin 3 → Fin 4 → Trit
A₂₈₆t23 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t23 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t23 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₃-bound。
L₂₈₆t23 : Mat₃
L₂₈₆t23 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t23 : Mat₃
R₂₈₆t23 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t23 : Mat₃
L̂₂₈₆t23 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t23 : Mat₃
R̂₂₈₆t23 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t23 : Fin 3 → Mat₃
C₂₈₆t23 k = (tr₃ (mm₃ L₂₈₆t23 (mm₃ (B₉₃ k) R₂₈₆t23)))
eqA₂₈₆t23 : ∀ k i j → sumFin (λ l → (A₂₈₆t23 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t23 k i j)
eqA₂₈₆t23 fzero fzero fzero = refl
eqA₂₈₆t23 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t23 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t23 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t23 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t23 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t23 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t23 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t23 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t23 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t23 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t23 (tr₃ (C₂₈₆t23 k))) R̂₂₈₆t23) i j ≡ (B₉₃ k i j)
eqB₂₈₆t23 fzero fzero fzero = refl
eqB₂₈₆t23 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t23 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t23 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t23 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t23 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t23 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t23 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t23 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t23 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t23 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t23 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t23 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t23 {r} ρ = V₉₃-bound r (transport-matᵀ C₂₈₆t23 L̂₂₈₆t23 R̂₂₈₆t23 B₉₃ eqB₂₈₆t23 (to-basis C₂₈₆t23 (leaf-coef B₂₈₆ A₂₈₆t23 C₂₈₆t23 eqA₂₈₆t23 ρ)))

--   型 24: rk = 1, e = 3, Sel = [22]（1 条）; 目标轨道 55（backtracking, 界 12）; 证书叶 112 片
A₂₈₆t24 : Fin 3 → Fin 4 → Trit
A₂₈₆t24 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t24 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t24 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₅-bound。
L₂₈₆t24 : Mat₃
L₂₈₆t24 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t24 : Mat₃
R₂₈₆t24 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t24 : Mat₃
L̂₂₈₆t24 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t24 : Mat₃
R̂₂₈₆t24 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t24 : Fin 3 → Mat₃
C₂₈₆t24 k = (tr₃ (mm₃ L₂₈₆t24 (mm₃ (B₅₅ k) R₂₈₆t24)))
eqA₂₈₆t24 : ∀ k i j → sumFin (λ l → (A₂₈₆t24 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t24 k i j)
eqA₂₈₆t24 fzero fzero fzero = refl
eqA₂₈₆t24 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t24 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t24 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t24 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t24 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t24 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t24 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t24 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t24 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t24 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t24 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t24 (tr₃ (C₂₈₆t24 k))) R̂₂₈₆t24) i j ≡ (B₅₅ k i j)
eqB₂₈₆t24 fzero fzero fzero = refl
eqB₂₈₆t24 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t24 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t24 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t24 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t24 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t24 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t24 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t24 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t24 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t24 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t24 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t24 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t24 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t24 {r} ρ = V₅₅-bound r (transport-matᵀ C₂₈₆t24 L̂₂₈₆t24 R̂₂₈₆t24 B₅₅ eqB₂₈₆t24 (to-basis C₂₈₆t24 (leaf-coef B₂₈₆ A₂₈₆t24 C₂₈₆t24 eqA₂₈₆t24 ρ)))

--   型 25: rk = 1, e = 3, Sel = [23]（1 条）; 目标轨道 60（backtracking, 界 12）; 证书叶 112 片
A₂₈₆t25 : Fin 3 → Fin 4 → Trit
A₂₈₆t25 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t25 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t25 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₀-bound。
L₂₈₆t25 : Mat₃
L₂₈₆t25 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t25 : Mat₃
R₂₈₆t25 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t25 : Mat₃
L̂₂₈₆t25 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₂₈₆t25 : Mat₃
R̂₂₈₆t25 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₂₈₆t25 : Fin 3 → Mat₃
C₂₈₆t25 k = (tr₃ (mm₃ L₂₈₆t25 (mm₃ (B₆₀ k) R₂₈₆t25)))
eqA₂₈₆t25 : ∀ k i j → sumFin (λ l → (A₂₈₆t25 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t25 k i j)
eqA₂₈₆t25 fzero fzero fzero = refl
eqA₂₈₆t25 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t25 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t25 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t25 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t25 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t25 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t25 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t25 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t25 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t25 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t25 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t25 (tr₃ (C₂₈₆t25 k))) R̂₂₈₆t25) i j ≡ (B₆₀ k i j)
eqB₂₈₆t25 fzero fzero fzero = refl
eqB₂₈₆t25 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t25 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t25 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t25 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t25 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t25 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t25 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t25 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t25 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t25 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t25 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t25 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t25 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t25 {r} ρ = V₆₀-bound r (transport-matᵀ C₂₈₆t25 L̂₂₈₆t25 R̂₂₈₆t25 B₆₀ eqB₂₈₆t25 (to-basis C₂₈₆t25 (leaf-coef B₂₈₆ A₂₈₆t25 C₂₈₆t25 eqA₂₈₆t25 ρ)))

--   型 26: rk = 1, e = 3, Sel = [24]（1 条）; 目标轨道 78（degenerate, 界 12）; 证书叶 112 片
A₂₈₆t26 : Fin 3 → Fin 4 → Trit
A₂₈₆t26 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t26 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t26 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₈-bound。
L₂₈₆t26 : Mat₃
L₂₈₆t26 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t26 : Mat₃
R₂₈₆t26 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t26 : Mat₃
L̂₂₈₆t26 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t26 : Mat₃
R̂₂₈₆t26 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t26 : Fin 3 → Mat₃
C₂₈₆t26 k = (mm₃ L₂₈₆t26 (mm₃ (B₇₈ k) R₂₈₆t26))
eqA₂₈₆t26 : ∀ k i j → sumFin (λ l → (A₂₈₆t26 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t26 k i j)
eqA₂₈₆t26 fzero fzero fzero = refl
eqA₂₈₆t26 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t26 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t26 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t26 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t26 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t26 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t26 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t26 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t26 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t26 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t26 (C₂₈₆t26 k)) R̂₂₈₆t26) i j ≡ (B₇₈ k i j)
eqB₂₈₆t26 fzero fzero fzero = refl
eqB₂₈₆t26 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t26 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t26 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t26 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t26 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t26 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t26 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t26 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t26 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t26 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t26 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t26 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t26 {r} ρ = V₇₈-bound r (transport-mat C₂₈₆t26 L̂₂₈₆t26 R̂₂₈₆t26 B₇₈ eqB₂₈₆t26 (to-basis C₂₈₆t26 (leaf-coef B₂₈₆ A₂₈₆t26 C₂₈₆t26 eqA₂₈₆t26 ρ)))

--   型 27: rk = 1, e = 3, Sel = [25]（1 条）; 目标轨道 85（degenerate, 界 12）; 证书叶 112 片
A₂₈₆t27 : Fin 3 → Fin 4 → Trit
A₂₈₆t27 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t27 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t27 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₈₅-bound。
L₂₈₆t27 : Mat₃
L₂₈₆t27 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t27 : Mat₃
R₂₈₆t27 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t27 : Mat₃
L̂₂₈₆t27 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t27 : Mat₃
R̂₂₈₆t27 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t27 : Fin 3 → Mat₃
C₂₈₆t27 k = (mm₃ L₂₈₆t27 (mm₃ (B₈₅ k) R₂₈₆t27))
eqA₂₈₆t27 : ∀ k i j → sumFin (λ l → (A₂₈₆t27 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t27 k i j)
eqA₂₈₆t27 fzero fzero fzero = refl
eqA₂₈₆t27 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t27 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t27 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t27 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t27 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t27 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t27 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t27 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t27 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t27 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t27 (C₂₈₆t27 k)) R̂₂₈₆t27) i j ≡ (B₈₅ k i j)
eqB₂₈₆t27 fzero fzero fzero = refl
eqB₂₈₆t27 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t27 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t27 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t27 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t27 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t27 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t27 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t27 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t27 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t27 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t27 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t27 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t27 {r} ρ = V₈₅-bound r (transport-mat C₂₈₆t27 L̂₂₈₆t27 R̂₂₈₆t27 B₈₅ eqB₂₈₆t27 (to-basis C₂₈₆t27 (leaf-coef B₂₈₆ A₂₈₆t27 C₂₈₆t27 eqA₂₈₆t27 ρ)))

--   型 28: rk = 1, e = 3, Sel = [26]（1 条）; 目标轨道 48（degenerate, 界 11）; 证书叶 56 片
A₂₈₆t28 : Fin 3 → Fin 4 → Trit
A₂₈₆t28 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t28 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t28 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₈-bound。
L₂₈₆t28 : Mat₃
L₂₈₆t28 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t28 : Mat₃
R₂₈₆t28 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t28 : Mat₃
L̂₂₈₆t28 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t28 : Mat₃
R̂₂₈₆t28 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t28 : Fin 3 → Mat₃
C₂₈₆t28 k = (mm₃ L₂₈₆t28 (mm₃ (B₄₈ k) R₂₈₆t28))
eqA₂₈₆t28 : ∀ k i j → sumFin (λ l → (A₂₈₆t28 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t28 k i j)
eqA₂₈₆t28 fzero fzero fzero = refl
eqA₂₈₆t28 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t28 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t28 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t28 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t28 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t28 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t28 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t28 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t28 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t28 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t28 (C₂₈₆t28 k)) R̂₂₈₆t28) i j ≡ (B₄₈ k i j)
eqB₂₈₆t28 fzero fzero fzero = refl
eqB₂₈₆t28 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t28 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t28 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t28 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t28 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t28 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t28 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t28 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t28 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t28 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t28 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t28 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t28 {r} ρ = V₄₈-bound r (transport-mat C₂₈₆t28 L̂₂₈₆t28 R̂₂₈₆t28 B₄₈ eqB₂₈₆t28 (to-basis C₂₈₆t28 (leaf-coef B₂₈₆ A₂₈₆t28 C₂₈₆t28 eqA₂₈₆t28 ρ)))

--   型 29: rk = 1, e = 3, Sel = [27]（1 条）; 目标轨道 90（degenerate, 界 12）; 证书叶 56 片
A₂₈₆t29 : Fin 3 → Fin 4 → Trit
A₂₈₆t29 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t29 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t29 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₀-bound。
L₂₈₆t29 : Mat₃
L₂₈₆t29 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t29 : Mat₃
R₂₈₆t29 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t29 : Mat₃
L̂₂₈₆t29 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t29 : Mat₃
R̂₂₈₆t29 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t29 : Fin 3 → Mat₃
C₂₈₆t29 k = (mm₃ L₂₈₆t29 (mm₃ (B₉₀ k) R₂₈₆t29))
eqA₂₈₆t29 : ∀ k i j → sumFin (λ l → (A₂₈₆t29 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t29 k i j)
eqA₂₈₆t29 fzero fzero fzero = refl
eqA₂₈₆t29 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t29 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t29 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t29 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t29 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t29 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t29 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t29 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t29 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t29 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t29 (C₂₈₆t29 k)) R̂₂₈₆t29) i j ≡ (B₉₀ k i j)
eqB₂₈₆t29 fzero fzero fzero = refl
eqB₂₈₆t29 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t29 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t29 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t29 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t29 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t29 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t29 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t29 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t29 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t29 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t29 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t29 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t29 {r} ρ = V₉₀-bound r (transport-mat C₂₈₆t29 L̂₂₈₆t29 R̂₂₈₆t29 B₉₀ eqB₂₈₆t29 (to-basis C₂₈₆t29 (leaf-coef B₂₈₆ A₂₈₆t29 C₂₈₆t29 eqA₂₈₆t29 ρ)))

--   型 30: rk = 1, e = 3, Sel = [28]（1 条）; 目标轨道 93（degenerate, 界 12）; 证书叶 56 片
A₂₈₆t30 : Fin 3 → Fin 4 → Trit
A₂₈₆t30 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t30 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t30 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₃-bound。
L₂₈₆t30 : Mat₃
L₂₈₆t30 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t30 : Mat₃
R₂₈₆t30 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t30 : Mat₃
L̂₂₈₆t30 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t30 : Mat₃
R̂₂₈₆t30 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t30 : Fin 3 → Mat₃
C₂₈₆t30 k = (mm₃ L₂₈₆t30 (mm₃ (B₉₃ k) R₂₈₆t30))
eqA₂₈₆t30 : ∀ k i j → sumFin (λ l → (A₂₈₆t30 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t30 k i j)
eqA₂₈₆t30 fzero fzero fzero = refl
eqA₂₈₆t30 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t30 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t30 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t30 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t30 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t30 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t30 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t30 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t30 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t30 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t30 (C₂₈₆t30 k)) R̂₂₈₆t30) i j ≡ (B₉₃ k i j)
eqB₂₈₆t30 fzero fzero fzero = refl
eqB₂₈₆t30 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t30 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t30 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t30 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t30 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t30 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t30 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t30 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t30 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t30 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t30 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t30 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t30 {r} ρ = V₉₃-bound r (transport-mat C₂₈₆t30 L̂₂₈₆t30 R̂₂₈₆t30 B₉₃ eqB₂₈₆t30 (to-basis C₂₈₆t30 (leaf-coef B₂₈₆ A₂₈₆t30 C₂₈₆t30 eqA₂₈₆t30 ρ)))

--   型 31: rk = 3, e = 1, Sel = [3, 6, 8, 10, 14, 16, 21, 22, 27, 29, 33, 35, 37]（13 条）; 目标轨道 3（flatten, 界 9）; 证书叶 44 片
A₂₈₆t31 : Fin 1 → Fin 4 → Trit
A₂₈₆t31 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₂₈₆t31 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t31 c k) ⊗ (T₂₈₆ k y z))) r → 9 ≤ r
hyp₂₈₆t31 = line-bound≡ B₂₈₆ A₂₈₆t31 9 refl

--   型 32: rk = 1, e = 3, Sel = [29]（1 条）; 目标轨道 56（degenerate, 界 11）; 证书叶 28 片
A₂₈₆t32 : Fin 3 → Fin 4 → Trit
A₂₈₆t32 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t32 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t32 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₆-bound。
L₂₈₆t32 : Mat₃
L₂₈₆t32 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t32 : Mat₃
R₂₈₆t32 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t32 : Mat₃
L̂₂₈₆t32 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t32 : Mat₃
R̂₂₈₆t32 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t32 : Fin 3 → Mat₃
C₂₈₆t32 k = (tr₃ (mm₃ L₂₈₆t32 (mm₃ (B₅₆ k) R₂₈₆t32)))
eqA₂₈₆t32 : ∀ k i j → sumFin (λ l → (A₂₈₆t32 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t32 k i j)
eqA₂₈₆t32 fzero fzero fzero = refl
eqA₂₈₆t32 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t32 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t32 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t32 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t32 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t32 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t32 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t32 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t32 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t32 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t32 (tr₃ (C₂₈₆t32 k))) R̂₂₈₆t32) i j ≡ (B₅₆ k i j)
eqB₂₈₆t32 fzero fzero fzero = refl
eqB₂₈₆t32 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t32 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t32 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t32 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t32 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t32 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t32 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t32 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t32 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t32 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t32 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t32 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t32 {r} ρ = V₅₆-bound r (transport-matᵀ C₂₈₆t32 L̂₂₈₆t32 R̂₂₈₆t32 B₅₆ eqB₂₈₆t32 (to-basis C₂₈₆t32 (leaf-coef B₂₈₆ A₂₈₆t32 C₂₈₆t32 eqA₂₈₆t32 ρ)))

--   型 33: rk = 2, e = 2, Sel = [3, 23, 25, 30]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 301 片
A₂₈₆t33 : Fin 2 → Fin 4 → Trit
A₂₈₆t33 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t33 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t33 : Mat₃
L₂₈₆t33 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t33 : Mat₃
R₂₈₆t33 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t33 : Mat₃
L̂₂₈₆t33 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t33 : Mat₃
R̂₂₈₆t33 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t33 : Fin 2 → Mat₃
C₂₈₆t33 k = (mm₃ L₂₈₆t33 (mm₃ (B₁₆ k) R₂₈₆t33))
eqA₂₈₆t33 : ∀ k i j → sumFin (λ l → (A₂₈₆t33 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t33 k i j)
eqA₂₈₆t33 fzero fzero fzero = refl
eqA₂₈₆t33 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t33 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t33 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t33 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t33 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t33 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t33 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t33 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t33 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t33 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t33 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t33 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t33 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t33 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t33 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t33 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t33 (C₂₈₆t33 k)) R̂₂₈₆t33) i j ≡ (B₁₆ k i j)
eqB₂₈₆t33 fzero fzero fzero = refl
eqB₂₈₆t33 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t33 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t33 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t33 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t33 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t33 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t33 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t33 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t33 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t33 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t33 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t33 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t33 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t33 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t33 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t33 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t33 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t33 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t33 L̂₂₈₆t33 R̂₂₈₆t33 B₁₆ eqB₂₈₆t33 (to-basis C₂₈₆t33 (leaf-coef B₂₈₆ A₂₈₆t33 C₂₈₆t33 eqA₂₈₆t33 ρ)))

--   型 34: rk = 2, e = 2, Sel = [6, 19, 30, 38]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 140 片
A₂₈₆t34 : Fin 2 → Fin 4 → Trit
A₂₈₆t34 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t34 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t34 : Mat₃
L₂₈₆t34 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t34 : Mat₃
R₂₈₆t34 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t34 : Mat₃
L̂₂₈₆t34 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t34 : Mat₃
R̂₂₈₆t34 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t34 : Fin 2 → Mat₃
C₂₈₆t34 k = (mm₃ L₂₈₆t34 (mm₃ (B₁₆ k) R₂₈₆t34))
eqA₂₈₆t34 : ∀ k i j → sumFin (λ l → (A₂₈₆t34 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t34 k i j)
eqA₂₈₆t34 fzero fzero fzero = refl
eqA₂₈₆t34 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t34 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t34 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t34 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t34 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t34 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t34 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t34 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t34 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t34 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t34 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t34 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t34 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t34 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t34 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t34 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t34 (C₂₈₆t34 k)) R̂₂₈₆t34) i j ≡ (B₁₆ k i j)
eqB₂₈₆t34 fzero fzero fzero = refl
eqB₂₈₆t34 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t34 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t34 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t34 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t34 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t34 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t34 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t34 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t34 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t34 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t34 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t34 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t34 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t34 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t34 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t34 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t34 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t34 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t34 L̂₂₈₆t34 R̂₂₈₆t34 B₁₆ eqB₂₈₆t34 (to-basis C₂₈₆t34 (leaf-coef B₂₈₆ A₂₈₆t34 C₂₈₆t34 eqA₂₈₆t34 ρ)))

--   型 35: rk = 2, e = 2, Sel = [7, 18, 30, 33]（4 条）; 目标轨道 13（backtracking, 界 11）; 证书叶 16 片
A₂₈₆t35 : Fin 2 → Fin 4 → Trit
A₂₈₆t35 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t35 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₃-bound。
L₂₈₆t35 : Mat₃
L₂₈₆t35 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t35 : Mat₃
R₂₈₆t35 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t35 : Mat₃
L̂₂₈₆t35 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t35 : Mat₃
R̂₂₈₆t35 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t35 : Fin 2 → Mat₃
C₂₈₆t35 k = (mm₃ L₂₈₆t35 (mm₃ (B₁₃ k) R₂₈₆t35))
eqA₂₈₆t35 : ∀ k i j → sumFin (λ l → (A₂₈₆t35 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t35 k i j)
eqA₂₈₆t35 fzero fzero fzero = refl
eqA₂₈₆t35 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t35 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t35 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t35 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t35 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t35 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t35 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t35 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t35 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t35 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t35 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t35 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t35 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t35 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t35 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t35 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t35 (C₂₈₆t35 k)) R̂₂₈₆t35) i j ≡ (B₁₃ k i j)
eqB₂₈₆t35 fzero fzero fzero = refl
eqB₂₈₆t35 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t35 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t35 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t35 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t35 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t35 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t35 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t35 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t35 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t35 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t35 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t35 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t35 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t35 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t35 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t35 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t35 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t35 {r} ρ = V₁₃-bound r (transport-mat C₂₈₆t35 L̂₂₈₆t35 R̂₂₈₆t35 B₁₃ eqB₂₈₆t35 (to-basis C₂₈₆t35 (leaf-coef B₂₈₆ A₂₈₆t35 C₂₈₆t35 eqA₂₈₆t35 ρ)))

--   型 36: rk = 1, e = 3, Sel = [30]（1 条）; 目标轨道 97（degenerate, 界 11）; 证书叶 4 片
A₂₈₆t36 : Fin 3 → Fin 4 → Trit
A₂₈₆t36 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t36 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t36 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₇-bound。
L₂₈₆t36 : Mat₃
L₂₈₆t36 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t36 : Mat₃
R₂₈₆t36 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t36 : Mat₃
L̂₂₈₆t36 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t36 : Mat₃
R̂₂₈₆t36 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t36 : Fin 3 → Mat₃
C₂₈₆t36 k = (mm₃ L₂₈₆t36 (mm₃ (B₉₇ k) R₂₈₆t36))
eqA₂₈₆t36 : ∀ k i j → sumFin (λ l → (A₂₈₆t36 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t36 k i j)
eqA₂₈₆t36 fzero fzero fzero = refl
eqA₂₈₆t36 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t36 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t36 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t36 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t36 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t36 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t36 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t36 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t36 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t36 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t36 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t36 (C₂₈₆t36 k)) R̂₂₈₆t36) i j ≡ (B₉₇ k i j)
eqB₂₈₆t36 fzero fzero fzero = refl
eqB₂₈₆t36 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t36 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t36 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t36 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t36 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t36 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t36 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t36 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t36 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t36 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t36 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t36 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t36 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t36 {r} ρ = V₉₇-bound r (transport-mat C₂₈₆t36 L̂₂₈₆t36 R̂₂₈₆t36 B₉₇ eqB₂₈₆t36 (to-basis C₂₈₆t36 (leaf-coef B₂₈₆ A₂₈₆t36 C₂₈₆t36 eqA₂₈₆t36 ρ)))

--   型 37: rk = 2, e = 2, Sel = [10, 19, 25, 31]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 188 片
A₂₈₆t37 : Fin 2 → Fin 4 → Trit
A₂₈₆t37 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t37 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t37 : Mat₃
L₂₈₆t37 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t37 : Mat₃
R₂₈₆t37 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t37 : Mat₃
L̂₂₈₆t37 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t37 : Mat₃
R̂₂₈₆t37 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t37 : Fin 2 → Mat₃
C₂₈₆t37 k = (mm₃ L₂₈₆t37 (mm₃ (B₁₆ k) R₂₈₆t37))
eqA₂₈₆t37 : ∀ k i j → sumFin (λ l → (A₂₈₆t37 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t37 k i j)
eqA₂₈₆t37 fzero fzero fzero = refl
eqA₂₈₆t37 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t37 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t37 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t37 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t37 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t37 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t37 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t37 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t37 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t37 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t37 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t37 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t37 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t37 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t37 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t37 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t37 (C₂₈₆t37 k)) R̂₂₈₆t37) i j ≡ (B₁₆ k i j)
eqB₂₈₆t37 fzero fzero fzero = refl
eqB₂₈₆t37 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t37 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t37 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t37 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t37 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t37 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t37 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t37 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t37 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t37 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t37 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t37 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t37 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t37 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t37 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t37 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t37 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t37 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t37 L̂₂₈₆t37 R̂₂₈₆t37 B₁₆ eqB₂₈₆t37 (to-basis C₂₈₆t37 (leaf-coef B₂₈₆ A₂₈₆t37 C₂₈₆t37 eqA₂₈₆t37 ρ)))

--   型 38: rk = 2, e = 2, Sel = [9, 18, 29, 31]（4 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 16 片
A₂₈₆t38 : Fin 2 → Fin 4 → Trit
A₂₈₆t38 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t38 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₂₈₆t38 : Mat₃
L₂₈₆t38 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t38 : Mat₃
R₂₈₆t38 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t38 : Mat₃
L̂₂₈₆t38 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t38 : Mat₃
R̂₂₈₆t38 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t38 : Fin 2 → Mat₃
C₂₈₆t38 k = (mm₃ L₂₈₆t38 (mm₃ (B₁₄ k) R₂₈₆t38))
eqA₂₈₆t38 : ∀ k i j → sumFin (λ l → (A₂₈₆t38 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t38 k i j)
eqA₂₈₆t38 fzero fzero fzero = refl
eqA₂₈₆t38 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t38 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t38 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t38 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t38 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t38 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t38 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t38 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t38 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t38 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t38 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t38 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t38 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t38 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t38 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t38 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t38 (C₂₈₆t38 k)) R̂₂₈₆t38) i j ≡ (B₁₄ k i j)
eqB₂₈₆t38 fzero fzero fzero = refl
eqB₂₈₆t38 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t38 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t38 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t38 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t38 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t38 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t38 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t38 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t38 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t38 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t38 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t38 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t38 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t38 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t38 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t38 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t38 c k) ⊗ (T₂₈₆ k y z))) r → 10 ≤ r
hyp₂₈₆t38 {r} ρ = V₁₄-bound r (transport-mat C₂₈₆t38 L̂₂₈₆t38 R̂₂₈₆t38 B₁₄ eqB₂₈₆t38 (to-basis C₂₈₆t38 (leaf-coef B₂₈₆ A₂₈₆t38 C₂₈₆t38 eqA₂₈₆t38 ρ)))

--   型 39: rk = 2, e = 2, Sel = [8, 17, 30, 31]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 4 片
A₂₈₆t39 : Fin 2 → Fin 4 → Trit
A₂₈₆t39 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t39 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t39 : Mat₃
L₂₈₆t39 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t39 : Mat₃
R₂₈₆t39 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t39 : Mat₃
L̂₂₈₆t39 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₂₈₆t39 : Mat₃
R̂₂₈₆t39 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t39 : Fin 2 → Mat₃
C₂₈₆t39 k = (mm₃ L₂₈₆t39 (mm₃ (B₁₆ k) R₂₈₆t39))
eqA₂₈₆t39 : ∀ k i j → sumFin (λ l → (A₂₈₆t39 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t39 k i j)
eqA₂₈₆t39 fzero fzero fzero = refl
eqA₂₈₆t39 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t39 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t39 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t39 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t39 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t39 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t39 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t39 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t39 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t39 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t39 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t39 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t39 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t39 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t39 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t39 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t39 (C₂₈₆t39 k)) R̂₂₈₆t39) i j ≡ (B₁₆ k i j)
eqB₂₈₆t39 fzero fzero fzero = refl
eqB₂₈₆t39 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t39 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t39 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t39 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t39 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t39 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t39 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t39 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t39 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t39 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t39 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t39 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t39 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t39 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t39 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t39 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t39 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t39 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t39 L̂₂₈₆t39 R̂₂₈₆t39 B₁₆ eqB₂₈₆t39 (to-basis C₂₈₆t39 (leaf-coef B₂₈₆ A₂₈₆t39 C₂₈₆t39 eqA₂₈₆t39 ρ)))

--   型 40: rk = 1, e = 3, Sel = [31]（1 条）; 目标轨道 53（degenerate, 界 11）; 证书叶 12 片
A₂₈₆t40 : Fin 3 → Fin 4 → Trit
A₂₈₆t40 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t40 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t40 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₃-bound。
L₂₈₆t40 : Mat₃
L₂₈₆t40 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t40 : Mat₃
R₂₈₆t40 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t40 : Mat₃
L̂₂₈₆t40 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t40 : Mat₃
R̂₂₈₆t40 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t40 : Fin 3 → Mat₃
C₂₈₆t40 k = (tr₃ (mm₃ L₂₈₆t40 (mm₃ (B₅₃ k) R₂₈₆t40)))
eqA₂₈₆t40 : ∀ k i j → sumFin (λ l → (A₂₈₆t40 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t40 k i j)
eqA₂₈₆t40 fzero fzero fzero = refl
eqA₂₈₆t40 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t40 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t40 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t40 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t40 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t40 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t40 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t40 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t40 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t40 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t40 (tr₃ (C₂₈₆t40 k))) R̂₂₈₆t40) i j ≡ (B₅₃ k i j)
eqB₂₈₆t40 fzero fzero fzero = refl
eqB₂₈₆t40 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t40 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t40 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t40 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t40 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t40 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t40 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t40 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t40 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t40 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t40 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t40 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t40 {r} ρ = V₅₃-bound r (transport-matᵀ C₂₈₆t40 L̂₂₈₆t40 R̂₂₈₆t40 B₅₃ eqB₂₈₆t40 (to-basis C₂₈₆t40 (leaf-coef B₂₈₆ A₂₈₆t40 C₂₈₆t40 eqA₂₈₆t40 ρ)))

--   型 41: rk = 1, e = 3, Sel = [32]（1 条）; 目标轨道 78（degenerate, 界 12）; 证书叶 12 片
A₂₈₆t41 : Fin 3 → Fin 4 → Trit
A₂₈₆t41 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t41 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t41 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₈-bound。
L₂₈₆t41 : Mat₃
L₂₈₆t41 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t41 : Mat₃
R₂₈₆t41 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t41 : Mat₃
L̂₂₈₆t41 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t41 : Mat₃
R̂₂₈₆t41 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t41 : Fin 3 → Mat₃
C₂₈₆t41 k = (mm₃ L₂₈₆t41 (mm₃ (B₇₈ k) R₂₈₆t41))
eqA₂₈₆t41 : ∀ k i j → sumFin (λ l → (A₂₈₆t41 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t41 k i j)
eqA₂₈₆t41 fzero fzero fzero = refl
eqA₂₈₆t41 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t41 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t41 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t41 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t41 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t41 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t41 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t41 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t41 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t41 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t41 (C₂₈₆t41 k)) R̂₂₈₆t41) i j ≡ (B₇₈ k i j)
eqB₂₈₆t41 fzero fzero fzero = refl
eqB₂₈₆t41 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t41 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t41 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t41 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t41 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t41 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t41 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t41 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t41 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t41 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t41 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t41 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t41 {r} ρ = V₇₈-bound r (transport-mat C₂₈₆t41 L̂₂₈₆t41 R̂₂₈₆t41 B₇₈ eqB₂₈₆t41 (to-basis C₂₈₆t41 (leaf-coef B₂₈₆ A₂₈₆t41 C₂₈₆t41 eqA₂₈₆t41 ρ)))

--   型 42: rk = 1, e = 3, Sel = [33]（1 条）; 目标轨道 75（degenerate, 界 12）; 证书叶 12 片
A₂₈₆t42 : Fin 3 → Fin 4 → Trit
A₂₈₆t42 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t42 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t42 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₅-bound。
L₂₈₆t42 : Mat₃
L₂₈₆t42 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t42 : Mat₃
R₂₈₆t42 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t42 : Mat₃
L̂₂₈₆t42 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t42 : Mat₃
R̂₂₈₆t42 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t42 : Fin 3 → Mat₃
C₂₈₆t42 k = (mm₃ L₂₈₆t42 (mm₃ (B₇₅ k) R₂₈₆t42))
eqA₂₈₆t42 : ∀ k i j → sumFin (λ l → (A₂₈₆t42 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t42 k i j)
eqA₂₈₆t42 fzero fzero fzero = refl
eqA₂₈₆t42 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t42 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t42 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t42 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t42 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t42 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t42 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t42 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t42 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t42 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t42 (C₂₈₆t42 k)) R̂₂₈₆t42) i j ≡ (B₇₅ k i j)
eqB₂₈₆t42 fzero fzero fzero = refl
eqB₂₈₆t42 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t42 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t42 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t42 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t42 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t42 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t42 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t42 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t42 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t42 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t42 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t42 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t42 {r} ρ = V₇₅-bound r (transport-mat C₂₈₆t42 L̂₂₈₆t42 R̂₂₈₆t42 B₇₅ eqB₂₈₆t42 (to-basis C₂₈₆t42 (leaf-coef B₂₈₆ A₂₈₆t42 C₂₈₆t42 eqA₂₈₆t42 ρ)))

--   型 43: rk = 2, e = 2, Sel = [5, 17, 27, 34]（4 条）; 目标轨道 13（backtracking, 界 11）; 证书叶 281 片
A₂₈₆t43 : Fin 2 → Fin 4 → Trit
A₂₈₆t43 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t43 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₃-bound。
L₂₈₆t43 : Mat₃
L₂₈₆t43 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t43 : Mat₃
R₂₈₆t43 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t43 : Mat₃
L̂₂₈₆t43 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t43 : Mat₃
R̂₂₈₆t43 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t43 : Fin 2 → Mat₃
C₂₈₆t43 k = (mm₃ L₂₈₆t43 (mm₃ (B₁₃ k) R₂₈₆t43))
eqA₂₈₆t43 : ∀ k i j → sumFin (λ l → (A₂₈₆t43 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t43 k i j)
eqA₂₈₆t43 fzero fzero fzero = refl
eqA₂₈₆t43 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t43 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t43 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t43 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t43 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t43 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t43 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t43 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t43 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t43 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t43 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t43 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t43 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t43 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t43 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t43 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t43 (C₂₈₆t43 k)) R̂₂₈₆t43) i j ≡ (B₁₃ k i j)
eqB₂₈₆t43 fzero fzero fzero = refl
eqB₂₈₆t43 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t43 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t43 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t43 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t43 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t43 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t43 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t43 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t43 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t43 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t43 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t43 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t43 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t43 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t43 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t43 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t43 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t43 {r} ρ = V₁₃-bound r (transport-mat C₂₈₆t43 L̂₂₈₆t43 R̂₂₈₆t43 B₁₃ eqB₂₈₆t43 (to-basis C₂₈₆t43 (leaf-coef B₂₈₆ A₂₈₆t43 C₂₈₆t43 eqA₂₈₆t43 ρ)))

--   型 44: rk = 2, e = 2, Sel = [6, 18, 26, 34]（4 条）; 目标轨道 15（flatten, 界 9）; 证书叶 26 片
A₂₈₆t44 : Fin 2 → Fin 4 → Trit
A₂₈₆t44 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t44 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₅-bound。
L₂₈₆t44 : Mat₃
L₂₈₆t44 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t44 : Mat₃
R₂₈₆t44 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t44 : Mat₃
L̂₂₈₆t44 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t44 : Mat₃
R̂₂₈₆t44 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t44 : Fin 2 → Mat₃
C₂₈₆t44 k = (mm₃ L₂₈₆t44 (mm₃ (B₁₅ k) R₂₈₆t44))
eqA₂₈₆t44 : ∀ k i j → sumFin (λ l → (A₂₈₆t44 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t44 k i j)
eqA₂₈₆t44 fzero fzero fzero = refl
eqA₂₈₆t44 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t44 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t44 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t44 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t44 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t44 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t44 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t44 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t44 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t44 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t44 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t44 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t44 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t44 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t44 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t44 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t44 (C₂₈₆t44 k)) R̂₂₈₆t44) i j ≡ (B₁₅ k i j)
eqB₂₈₆t44 fzero fzero fzero = refl
eqB₂₈₆t44 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t44 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t44 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t44 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t44 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t44 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t44 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t44 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t44 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t44 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t44 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t44 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t44 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t44 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t44 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t44 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t44 c k) ⊗ (T₂₈₆ k y z))) r → 9 ≤ r
hyp₂₈₆t44 {r} ρ = V₁₅-bound r (transport-mat C₂₈₆t44 L̂₂₈₆t44 R̂₂₈₆t44 B₁₅ eqB₂₈₆t44 (to-basis C₂₈₆t44 (leaf-coef B₂₈₆ A₂₈₆t44 C₂₈₆t44 eqA₂₈₆t44 ρ)))

--   型 45: rk = 2, e = 2, Sel = [12, 15, 29, 34]（4 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 24 片
A₂₈₆t45 : Fin 2 → Fin 4 → Trit
A₂₈₆t45 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t45 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₂₈₆t45 : Mat₃
L₂₈₆t45 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t45 : Mat₃
R₂₈₆t45 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₂₈₆t45 : Mat₃
L̂₂₈₆t45 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t45 : Mat₃
R̂₂₈₆t45 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t45 : Fin 2 → Mat₃
C₂₈₆t45 k = (mm₃ L₂₈₆t45 (mm₃ (B₁₄ k) R₂₈₆t45))
eqA₂₈₆t45 : ∀ k i j → sumFin (λ l → (A₂₈₆t45 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t45 k i j)
eqA₂₈₆t45 fzero fzero fzero = refl
eqA₂₈₆t45 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t45 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t45 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t45 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t45 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t45 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t45 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t45 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t45 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t45 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t45 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t45 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t45 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t45 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t45 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t45 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t45 (C₂₈₆t45 k)) R̂₂₈₆t45) i j ≡ (B₁₄ k i j)
eqB₂₈₆t45 fzero fzero fzero = refl
eqB₂₈₆t45 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t45 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t45 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t45 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t45 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t45 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t45 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t45 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t45 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t45 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t45 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t45 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t45 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t45 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t45 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t45 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t45 c k) ⊗ (T₂₈₆ k y z))) r → 10 ≤ r
hyp₂₈₆t45 {r} ρ = V₁₄-bound r (transport-mat C₂₈₆t45 L̂₂₈₆t45 R̂₂₈₆t45 B₁₄ eqB₂₈₆t45 (to-basis C₂₈₆t45 (leaf-coef B₂₈₆ A₂₈₆t45 C₂₈₆t45 eqA₂₈₆t45 ρ)))

--   型 46: rk = 2, e = 2, Sel = [11, 14, 30, 34]（4 条）; 目标轨道 13（backtracking, 界 11）; 证书叶 8 片
A₂₈₆t46 : Fin 2 → Fin 4 → Trit
A₂₈₆t46 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t46 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₃-bound。
L₂₈₆t46 : Mat₃
L₂₈₆t46 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t46 : Mat₃
R₂₈₆t46 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t46 : Mat₃
L̂₂₈₆t46 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t46 : Mat₃
R̂₂₈₆t46 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t46 : Fin 2 → Mat₃
C₂₈₆t46 k = (mm₃ L₂₈₆t46 (mm₃ (B₁₃ k) R₂₈₆t46))
eqA₂₈₆t46 : ∀ k i j → sumFin (λ l → (A₂₈₆t46 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t46 k i j)
eqA₂₈₆t46 fzero fzero fzero = refl
eqA₂₈₆t46 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t46 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t46 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t46 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t46 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t46 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t46 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t46 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t46 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t46 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t46 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t46 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t46 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t46 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t46 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t46 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t46 (C₂₈₆t46 k)) R̂₂₈₆t46) i j ≡ (B₁₃ k i j)
eqB₂₈₆t46 fzero fzero fzero = refl
eqB₂₈₆t46 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t46 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t46 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t46 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t46 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t46 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t46 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t46 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t46 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t46 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t46 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t46 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t46 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t46 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t46 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t46 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t46 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t46 {r} ρ = V₁₃-bound r (transport-mat C₂₈₆t46 L̂₂₈₆t46 R̂₂₈₆t46 B₁₃ eqB₂₈₆t46 (to-basis C₂₈₆t46 (leaf-coef B₂₈₆ A₂₈₆t46 C₂₈₆t46 eqA₂₈₆t46 ρ)))

--   型 47: rk = 1, e = 3, Sel = [34]（1 条）; 目标轨道 96（degenerate, 界 11）; 证书叶 4 片
A₂₈₆t47 : Fin 3 → Fin 4 → Trit
A₂₈₆t47 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t47 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t47 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₆-bound。
L₂₈₆t47 : Mat₃
L₂₈₆t47 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t47 : Mat₃
R₂₈₆t47 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t47 : Mat₃
L̂₂₈₆t47 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t47 : Mat₃
R̂₂₈₆t47 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t47 : Fin 3 → Mat₃
C₂₈₆t47 k = (mm₃ L₂₈₆t47 (mm₃ (B₉₆ k) R₂₈₆t47))
eqA₂₈₆t47 : ∀ k i j → sumFin (λ l → (A₂₈₆t47 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t47 k i j)
eqA₂₈₆t47 fzero fzero fzero = refl
eqA₂₈₆t47 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t47 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t47 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t47 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t47 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t47 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t47 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t47 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t47 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t47 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t47 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t47 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t47 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t47 (C₂₈₆t47 k)) R̂₂₈₆t47) i j ≡ (B₉₆ k i j)
eqB₂₈₆t47 fzero fzero fzero = refl
eqB₂₈₆t47 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t47 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t47 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t47 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t47 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t47 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t47 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t47 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t47 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t47 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t47 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t47 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t47 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t47 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t47 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t47 {r} ρ = V₉₆-bound r (transport-mat C₂₈₆t47 L̂₂₈₆t47 R̂₂₈₆t47 B₉₆ eqB₂₈₆t47 (to-basis C₂₈₆t47 (leaf-coef B₂₈₆ A₂₈₆t47 C₂₈₆t47 eqA₂₈₆t47 ρ)))

--   型 48: rk = 1, e = 3, Sel = [35]（1 条）; 目标轨道 90（degenerate, 界 12）; 证书叶 8 片
A₂₈₆t48 : Fin 3 → Fin 4 → Trit
A₂₈₆t48 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t48 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t48 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₀-bound。
L₂₈₆t48 : Mat₃
L₂₈₆t48 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t48 : Mat₃
R₂₈₆t48 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t48 : Mat₃
L̂₂₈₆t48 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t48 : Mat₃
R̂₂₈₆t48 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t48 : Fin 3 → Mat₃
C₂₈₆t48 k = (mm₃ L₂₈₆t48 (mm₃ (B₉₀ k) R₂₈₆t48))
eqA₂₈₆t48 : ∀ k i j → sumFin (λ l → (A₂₈₆t48 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t48 k i j)
eqA₂₈₆t48 fzero fzero fzero = refl
eqA₂₈₆t48 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t48 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t48 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t48 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t48 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t48 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t48 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t48 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t48 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t48 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t48 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t48 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t48 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t48 (C₂₈₆t48 k)) R̂₂₈₆t48) i j ≡ (B₉₀ k i j)
eqB₂₈₆t48 fzero fzero fzero = refl
eqB₂₈₆t48 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t48 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t48 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t48 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t48 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t48 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t48 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t48 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t48 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t48 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t48 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t48 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t48 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t48 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t48 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t48 {r} ρ = V₉₀-bound r (transport-mat C₂₈₆t48 L̂₂₈₆t48 R̂₂₈₆t48 B₉₀ eqB₂₈₆t48 (to-basis C₂₈₆t48 (leaf-coef B₂₈₆ A₂₈₆t48 C₂₈₆t48 eqA₂₈₆t48 ρ)))

--   型 49: rk = 2, e = 2, Sel = [6, 17, 25, 36]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 328 片
A₂₈₆t49 : Fin 2 → Fin 4 → Trit
A₂₈₆t49 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t49 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t49 : Mat₃
L₂₈₆t49 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t49 : Mat₃
R₂₈₆t49 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t49 : Mat₃
L̂₂₈₆t49 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t49 : Mat₃
R̂₂₈₆t49 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t49 : Fin 2 → Mat₃
C₂₈₆t49 k = (mm₃ L₂₈₆t49 (mm₃ (B₁₆ k) R₂₈₆t49))
eqA₂₈₆t49 : ∀ k i j → sumFin (λ l → (A₂₈₆t49 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t49 k i j)
eqA₂₈₆t49 fzero fzero fzero = refl
eqA₂₈₆t49 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t49 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t49 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t49 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t49 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t49 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t49 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t49 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t49 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t49 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t49 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t49 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t49 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t49 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t49 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t49 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t49 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t49 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t49 (C₂₈₆t49 k)) R̂₂₈₆t49) i j ≡ (B₁₆ k i j)
eqB₂₈₆t49 fzero fzero fzero = refl
eqB₂₈₆t49 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t49 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t49 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t49 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t49 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t49 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t49 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t49 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t49 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t49 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t49 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t49 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t49 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t49 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t49 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t49 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t49 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t49 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t49 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t49 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t49 L̂₂₈₆t49 R̂₂₈₆t49 B₁₆ eqB₂₈₆t49 (to-basis C₂₈₆t49 (leaf-coef B₂₈₆ A₂₈₆t49 C₂₈₆t49 eqA₂₈₆t49 ρ)))

--   型 50: rk = 2, e = 2, Sel = [10, 15, 30, 36]（4 条）; 目标轨道 15（flatten, 界 9）; 证书叶 16 片
A₂₈₆t50 : Fin 2 → Fin 4 → Trit
A₂₈₆t50 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t50 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₅-bound。
L₂₈₆t50 : Mat₃
L₂₈₆t50 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t50 : Mat₃
R₂₈₆t50 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t50 : Mat₃
L̂₂₈₆t50 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t50 : Mat₃
R̂₂₈₆t50 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t50 : Fin 2 → Mat₃
C₂₈₆t50 k = (mm₃ L₂₈₆t50 (mm₃ (B₁₅ k) R₂₈₆t50))
eqA₂₈₆t50 : ∀ k i j → sumFin (λ l → (A₂₈₆t50 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t50 k i j)
eqA₂₈₆t50 fzero fzero fzero = refl
eqA₂₈₆t50 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t50 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t50 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t50 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t50 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t50 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t50 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t50 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t50 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t50 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t50 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t50 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t50 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t50 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t50 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t50 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t50 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t50 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t50 (C₂₈₆t50 k)) R̂₂₈₆t50) i j ≡ (B₁₅ k i j)
eqB₂₈₆t50 fzero fzero fzero = refl
eqB₂₈₆t50 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t50 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t50 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t50 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t50 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t50 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t50 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t50 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t50 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t50 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t50 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t50 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t50 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t50 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t50 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t50 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t50 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t50 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t50 c k) ⊗ (T₂₈₆ k y z))) r → 9 ≤ r
hyp₂₈₆t50 {r} ρ = V₁₅-bound r (transport-mat C₂₈₆t50 L̂₂₈₆t50 R̂₂₈₆t50 B₁₅ eqB₂₈₆t50 (to-basis C₂₈₆t50 (leaf-coef B₂₈₆ A₂₈₆t50 C₂₈₆t50 eqA₂₈₆t50 ρ)))

--   型 51: rk = 1, e = 3, Sel = [36]（1 条）; 目标轨道 72（degenerate, 界 11）; 证书叶 4 片
A₂₈₆t51 : Fin 3 → Fin 4 → Trit
A₂₈₆t51 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t51 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t51 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇₂-bound。
L₂₈₆t51 : Mat₃
L₂₈₆t51 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t51 : Mat₃
R₂₈₆t51 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t51 : Mat₃
L̂₂₈₆t51 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t51 : Mat₃
R̂₂₈₆t51 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t51 : Fin 3 → Mat₃
C₂₈₆t51 k = (mm₃ L₂₈₆t51 (mm₃ (B₇₂ k) R₂₈₆t51))
eqA₂₈₆t51 : ∀ k i j → sumFin (λ l → (A₂₈₆t51 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t51 k i j)
eqA₂₈₆t51 fzero fzero fzero = refl
eqA₂₈₆t51 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t51 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t51 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t51 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t51 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t51 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t51 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t51 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t51 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t51 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t51 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t51 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t51 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t51 (C₂₈₆t51 k)) R̂₂₈₆t51) i j ≡ (B₇₂ k i j)
eqB₂₈₆t51 fzero fzero fzero = refl
eqB₂₈₆t51 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t51 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t51 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t51 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t51 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t51 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t51 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t51 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t51 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t51 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t51 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t51 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t51 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t51 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t51 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t51 {r} ρ = V₇₂-bound r (transport-mat C₂₈₆t51 L̂₂₈₆t51 R̂₂₈₆t51 B₇₂ eqB₂₈₆t51 (to-basis C₂₈₆t51 (leaf-coef B₂₈₆ A₂₈₆t51 C₂₈₆t51 eqA₂₈₆t51 ρ)))

--   型 52: rk = 1, e = 3, Sel = [37]（1 条）; 目标轨道 93（degenerate, 界 12）; 证书叶 4 片
A₂₈₆t52 : Fin 3 → Fin 4 → Trit
A₂₈₆t52 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t52 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t52 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₃-bound。
L₂₈₆t52 : Mat₃
L₂₈₆t52 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t52 : Mat₃
R₂₈₆t52 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t52 : Mat₃
L̂₂₈₆t52 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t52 : Mat₃
R̂₂₈₆t52 i j = ((((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t52 : Fin 3 → Mat₃
C₂₈₆t52 k = (tr₃ (mm₃ L₂₈₆t52 (mm₃ (B₉₃ k) R₂₈₆t52)))
eqA₂₈₆t52 : ∀ k i j → sumFin (λ l → (A₂₈₆t52 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t52 k i j)
eqA₂₈₆t52 fzero fzero fzero = refl
eqA₂₈₆t52 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t52 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t52 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t52 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t52 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t52 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t52 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t52 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t52 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t52 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t52 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t52 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t52 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t52 (tr₃ (C₂₈₆t52 k))) R̂₂₈₆t52) i j ≡ (B₉₃ k i j)
eqB₂₈₆t52 fzero fzero fzero = refl
eqB₂₈₆t52 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t52 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t52 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t52 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t52 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t52 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t52 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t52 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t52 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t52 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t52 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t52 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t52 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t52 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t52 c k) ⊗ (T₂₈₆ k y z))) r → 12 ≤ r
hyp₂₈₆t52 {r} ρ = V₉₃-bound r (transport-matᵀ C₂₈₆t52 L̂₂₈₆t52 R̂₂₈₆t52 B₉₃ eqB₂₈₆t52 (to-basis C₂₈₆t52 (leaf-coef B₂₈₆ A₂₈₆t52 C₂₈₆t52 eqA₂₈₆t52 ρ)))

--   型 53: rk = 2, e = 2, Sel = [10, 17, 23, 38]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 52 片
A₂₈₆t53 : Fin 2 → Fin 4 → Trit
A₂₈₆t53 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t53 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t53 : Mat₃
L₂₈₆t53 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₂₈₆t53 : Mat₃
R₂₈₆t53 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t53 : Mat₃
L̂₂₈₆t53 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t53 : Mat₃
R̂₂₈₆t53 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t53 : Fin 2 → Mat₃
C₂₈₆t53 k = (mm₃ L₂₈₆t53 (mm₃ (B₁₆ k) R₂₈₆t53))
eqA₂₈₆t53 : ∀ k i j → sumFin (λ l → (A₂₈₆t53 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t53 k i j)
eqA₂₈₆t53 fzero fzero fzero = refl
eqA₂₈₆t53 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t53 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t53 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t53 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t53 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t53 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t53 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t53 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t53 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t53 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t53 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t53 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t53 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t53 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t53 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t53 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t53 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t53 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t53 (C₂₈₆t53 k)) R̂₂₈₆t53) i j ≡ (B₁₆ k i j)
eqB₂₈₆t53 fzero fzero fzero = refl
eqB₂₈₆t53 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t53 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t53 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t53 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t53 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t53 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t53 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t53 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t53 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t53 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t53 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t53 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t53 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t53 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t53 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t53 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t53 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t53 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t53 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t53 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t53 L̂₂₈₆t53 R̂₂₈₆t53 B₁₆ eqB₂₈₆t53 (to-basis C₂₈₆t53 (leaf-coef B₂₈₆ A₂₈₆t53 C₂₈₆t53 eqA₂₈₆t53 ρ)))

--   型 54: rk = 2, e = 2, Sel = [8, 15, 25, 38]（4 条）; 目标轨道 16（backtracking, 界 11）; 证书叶 32 片
A₂₈₆t54 : Fin 2 → Fin 4 → Trit
A₂₈₆t54 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t54 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₆-bound。
L₂₈₆t54 : Mat₃
L₂₈₆t54 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t54 : Mat₃
R₂₈₆t54 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t54 : Mat₃
L̂₂₈₆t54 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t54 : Mat₃
R̂₂₈₆t54 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₂₈₆t54 : Fin 2 → Mat₃
C₂₈₆t54 k = (mm₃ L₂₈₆t54 (mm₃ (B₁₆ k) R₂₈₆t54))
eqA₂₈₆t54 : ∀ k i j → sumFin (λ l → (A₂₈₆t54 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t54 k i j)
eqA₂₈₆t54 fzero fzero fzero = refl
eqA₂₈₆t54 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t54 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t54 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t54 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t54 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t54 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t54 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t54 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t54 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t54 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t54 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t54 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t54 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t54 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t54 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t54 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t54 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t54 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t54 (C₂₈₆t54 k)) R̂₂₈₆t54) i j ≡ (B₁₆ k i j)
eqB₂₈₆t54 fzero fzero fzero = refl
eqB₂₈₆t54 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t54 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t54 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t54 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t54 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t54 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t54 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t54 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t54 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t54 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t54 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t54 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t54 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t54 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t54 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t54 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t54 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t54 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t54 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t54 {r} ρ = V₁₆-bound r (transport-mat C₂₈₆t54 L̂₂₈₆t54 R̂₂₈₆t54 B₁₆ eqB₂₈₆t54 (to-basis C₂₈₆t54 (leaf-coef B₂₈₆ A₂₈₆t54 C₂₈₆t54 eqA₂₈₆t54 ρ)))

--   型 55: rk = 2, e = 2, Sel = [11, 18, 22, 38]（4 条）; 目标轨道 13（backtracking, 界 11）; 证书叶 32 片
A₂₈₆t55 : Fin 2 → Fin 4 → Trit
A₂₈₆t55 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t55 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₃-bound。
L₂₈₆t55 : Mat₃
L₂₈₆t55 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t55 : Mat₃
R₂₈₆t55 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t55 : Mat₃
L̂₂₈₆t55 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t55 : Mat₃
R̂₂₈₆t55 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t55 : Fin 2 → Mat₃
C₂₈₆t55 k = (mm₃ L₂₈₆t55 (mm₃ (B₁₃ k) R₂₈₆t55))
eqA₂₈₆t55 : ∀ k i j → sumFin (λ l → (A₂₈₆t55 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t55 k i j)
eqA₂₈₆t55 fzero fzero fzero = refl
eqA₂₈₆t55 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t55 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t55 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t55 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t55 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t55 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t55 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t55 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t55 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t55 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t55 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t55 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t55 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t55 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t55 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t55 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t55 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t55 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t55 (C₂₈₆t55 k)) R̂₂₈₆t55) i j ≡ (B₁₃ k i j)
eqB₂₈₆t55 fzero fzero fzero = refl
eqB₂₈₆t55 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t55 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t55 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t55 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t55 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t55 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t55 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t55 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t55 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t55 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t55 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t55 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t55 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t55 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t55 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t55 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t55 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t55 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t55 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t55 {r} ρ = V₁₃-bound r (transport-mat C₂₈₆t55 L̂₂₈₆t55 R̂₂₈₆t55 B₁₃ eqB₂₈₆t55 (to-basis C₂₈₆t55 (leaf-coef B₂₈₆ A₂₈₆t55 C₂₈₆t55 eqA₂₈₆t55 ρ)))

--   型 56: rk = 2, e = 2, Sel = [2, 33, 34, 38]（4 条）; 目标轨道 13（backtracking, 界 11）; 证书叶 4 片
A₂₈₆t56 : Fin 2 → Fin 4 → Trit
A₂₈₆t56 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t56 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₃-bound。
L₂₈₆t56 : Mat₃
L₂₈₆t56 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t56 : Mat₃
R₂₈₆t56 i j = ((((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t56 : Mat₃
L̂₂₈₆t56 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t56 : Mat₃
R̂₂₈₆t56 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t56 : Fin 2 → Mat₃
C₂₈₆t56 k = (mm₃ L₂₈₆t56 (mm₃ (B₁₃ k) R₂₈₆t56))
eqA₂₈₆t56 : ∀ k i j → sumFin (λ l → (A₂₈₆t56 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t56 k i j)
eqA₂₈₆t56 fzero fzero fzero = refl
eqA₂₈₆t56 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t56 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t56 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t56 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t56 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t56 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t56 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t56 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t56 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t56 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t56 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t56 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t56 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t56 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t56 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t56 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t56 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t56 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t56 (C₂₈₆t56 k)) R̂₂₈₆t56) i j ≡ (B₁₃ k i j)
eqB₂₈₆t56 fzero fzero fzero = refl
eqB₂₈₆t56 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t56 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t56 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t56 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t56 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t56 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t56 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t56 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t56 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t56 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t56 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t56 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t56 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t56 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t56 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t56 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t56 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t56 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t56 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t56 {r} ρ = V₁₃-bound r (transport-mat C₂₈₆t56 L̂₂₈₆t56 R̂₂₈₆t56 B₁₃ eqB₂₈₆t56 (to-basis C₂₈₆t56 (leaf-coef B₂₈₆ A₂₈₆t56 C₂₈₆t56 eqA₂₈₆t56 ρ)))

--   型 57: rk = 2, e = 2, Sel = [3, 31, 36, 38]（4 条）; 目标轨道 15（flatten, 界 9）; 证书叶 56 片
A₂₈₆t57 : Fin 2 → Fin 4 → Trit
A₂₈₆t57 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t57 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₅-bound。
L₂₈₆t57 : Mat₃
L₂₈₆t57 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t57 : Mat₃
R₂₈₆t57 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t57 : Mat₃
L̂₂₈₆t57 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t57 : Mat₃
R̂₂₈₆t57 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t57 : Fin 2 → Mat₃
C₂₈₆t57 k = (mm₃ L₂₈₆t57 (mm₃ (B₁₅ k) R₂₈₆t57))
eqA₂₈₆t57 : ∀ k i j → sumFin (λ l → (A₂₈₆t57 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t57 k i j)
eqA₂₈₆t57 fzero fzero fzero = refl
eqA₂₈₆t57 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t57 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t57 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t57 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t57 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t57 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t57 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t57 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t57 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t57 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t57 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t57 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t57 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t57 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t57 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t57 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t57 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t57 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t57 (C₂₈₆t57 k)) R̂₂₈₆t57) i j ≡ (B₁₅ k i j)
eqB₂₈₆t57 fzero fzero fzero = refl
eqB₂₈₆t57 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t57 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t57 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t57 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t57 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t57 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t57 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t57 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t57 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t57 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t57 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t57 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t57 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t57 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t57 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t57 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t57 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t57 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t57 c k) ⊗ (T₂₈₆ k y z))) r → 9 ≤ r
hyp₂₈₆t57 {r} ρ = V₁₅-bound r (transport-mat C₂₈₆t57 L̂₂₈₆t57 R̂₂₈₆t57 B₁₅ eqB₂₈₆t57 (to-basis C₂₈₆t57 (leaf-coef B₂₈₆ A₂₈₆t57 C₂₈₆t57 eqA₂₈₆t57 ρ)))

--   型 58: rk = 1, e = 3, Sel = [38]（1 条）; 目标轨道 97（degenerate, 界 11）; 证书叶 2 片
A₂₈₆t58 : Fin 3 → Fin 4 → Trit
A₂₈₆t58 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t58 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t58 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₉₇-bound。
L₂₈₆t58 : Mat₃
L₂₈₆t58 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t58 : Mat₃
R₂₈₆t58 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t58 : Mat₃
L̂₂₈₆t58 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t58 : Mat₃
R̂₂₈₆t58 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t58 : Fin 3 → Mat₃
C₂₈₆t58 k = (mm₃ L₂₈₆t58 (mm₃ (B₉₇ k) R₂₈₆t58))
eqA₂₈₆t58 : ∀ k i j → sumFin (λ l → (A₂₈₆t58 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t58 k i j)
eqA₂₈₆t58 fzero fzero fzero = refl
eqA₂₈₆t58 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t58 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t58 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t58 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t58 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t58 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t58 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t58 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t58 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t58 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t58 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t58 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t58 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t58 (C₂₈₆t58 k)) R̂₂₈₆t58) i j ≡ (B₉₇ k i j)
eqB₂₈₆t58 fzero fzero fzero = refl
eqB₂₈₆t58 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t58 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t58 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t58 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t58 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t58 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t58 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t58 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t58 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t58 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t58 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t58 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t58 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t58 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t58 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t58 {r} ρ = V₉₇-bound r (transport-mat C₂₈₆t58 L̂₂₈₆t58 R̂₂₈₆t58 B₉₇ eqB₂₈₆t58 (to-basis C₂₈₆t58 (leaf-coef B₂₈₆ A₂₈₆t58 C₂₈₆t58 eqA₂₈₆t58 ρ)))

--   型 59: rk = 2, e = 2, Sel = [10, 18, 24, 39]（4 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 56 片
A₂₈₆t59 : Fin 2 → Fin 4 → Trit
A₂₈₆t59 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t59 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₂₈₆t59 : Mat₃
L₂₈₆t59 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t59 : Mat₃
R₂₈₆t59 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t59 : Mat₃
L̂₂₈₆t59 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t59 : Mat₃
R̂₂₈₆t59 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t59 : Fin 2 → Mat₃
C₂₈₆t59 k = (mm₃ L₂₈₆t59 (mm₃ (B₁₄ k) R₂₈₆t59))
eqA₂₈₆t59 : ∀ k i j → sumFin (λ l → (A₂₈₆t59 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t59 k i j)
eqA₂₈₆t59 fzero fzero fzero = refl
eqA₂₈₆t59 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t59 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t59 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t59 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t59 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t59 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t59 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t59 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t59 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t59 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t59 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t59 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t59 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t59 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t59 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t59 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t59 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t59 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t59 (C₂₈₆t59 k)) R̂₂₈₆t59) i j ≡ (B₁₄ k i j)
eqB₂₈₆t59 fzero fzero fzero = refl
eqB₂₈₆t59 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t59 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t59 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t59 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t59 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t59 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t59 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t59 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t59 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t59 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t59 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t59 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t59 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t59 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t59 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t59 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t59 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t59 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t59 c k) ⊗ (T₂₈₆ k y z))) r → 10 ≤ r
hyp₂₈₆t59 {r} ρ = V₁₄-bound r (transport-mat C₂₈₆t59 L̂₂₈₆t59 R̂₂₈₆t59 B₁₄ eqB₂₈₆t59 (to-basis C₂₈₆t59 (leaf-coef B₂₈₆ A₂₈₆t59 C₂₈₆t59 eqA₂₈₆t59 ρ)))

--   型 60: rk = 2, e = 2, Sel = [5, 19, 29, 39]（4 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 112 片
A₂₈₆t60 : Fin 2 → Fin 4 → Trit
A₂₈₆t60 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t60 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₂₈₆t60 : Mat₃
L₂₈₆t60 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₂₈₆t60 : Mat₃
R₂₈₆t60 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₂₈₆t60 : Mat₃
L̂₂₈₆t60 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₂₈₆t60 : Mat₃
R̂₂₈₆t60 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t60 : Fin 2 → Mat₃
C₂₈₆t60 k = (mm₃ L₂₈₆t60 (mm₃ (B₁₄ k) R₂₈₆t60))
eqA₂₈₆t60 : ∀ k i j → sumFin (λ l → (A₂₈₆t60 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t60 k i j)
eqA₂₈₆t60 fzero fzero fzero = refl
eqA₂₈₆t60 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t60 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t60 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t60 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t60 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t60 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t60 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t60 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t60 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t60 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t60 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t60 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t60 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t60 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t60 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t60 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t60 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t60 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t60 (C₂₈₆t60 k)) R̂₂₈₆t60) i j ≡ (B₁₄ k i j)
eqB₂₈₆t60 fzero fzero fzero = refl
eqB₂₈₆t60 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t60 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t60 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t60 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t60 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t60 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t60 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t60 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t60 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t60 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t60 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t60 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t60 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t60 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t60 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t60 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t60 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t60 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t60 c k) ⊗ (T₂₈₆ k y z))) r → 10 ≤ r
hyp₂₈₆t60 {r} ρ = V₁₄-bound r (transport-mat C₂₈₆t60 L̂₂₈₆t60 R̂₂₈₆t60 B₁₄ eqB₂₈₆t60 (to-basis C₂₈₆t60 (leaf-coef B₂₈₆ A₂₈₆t60 C₂₈₆t60 eqA₂₈₆t60 ρ)))

--   型 61: rk = 3, e = 1, Sel = [2, 6, 7, 11, 15, 16, 20, 23, 27, 28, 31, 35, 39]（13 条）; 目标轨道 3（flatten, 界 9）; 证书叶 18 片
A₂₈₆t61 : Fin 1 → Fin 4 → Trit
A₂₈₆t61 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₂₈₆t61 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t61 c k) ⊗ (T₂₈₆ k y z))) r → 9 ≤ r
hyp₂₈₆t61 = line-bound≡ B₂₈₆ A₂₈₆t61 9 refl

--   型 62: rk = 2, e = 2, Sel = [3, 32, 34, 39]（4 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 204 片
A₂₈₆t62 : Fin 2 → Fin 4 → Trit
A₂₈₆t62 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₂₈₆t62 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₂₈₆t62 : Mat₃
L₂₈₆t62 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t62 : Mat₃
R₂₈₆t62 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t62 : Mat₃
L̂₂₈₆t62 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₂₈₆t62 : Mat₃
R̂₂₈₆t62 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₂₈₆t62 : Fin 2 → Mat₃
C₂₈₆t62 k = (mm₃ L₂₈₆t62 (mm₃ (B₁₄ k) R₂₈₆t62))
eqA₂₈₆t62 : ∀ k i j → sumFin (λ l → (A₂₈₆t62 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t62 k i j)
eqA₂₈₆t62 fzero fzero fzero = refl
eqA₂₈₆t62 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t62 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t62 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t62 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t62 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t62 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t62 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t62 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t62 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t62 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t62 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t62 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t62 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t62 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t62 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t62 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t62 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t62 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t62 (C₂₈₆t62 k)) R̂₂₈₆t62) i j ≡ (B₁₄ k i j)
eqB₂₈₆t62 fzero fzero fzero = refl
eqB₂₈₆t62 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t62 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t62 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t62 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t62 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t62 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t62 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t62 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t62 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t62 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t62 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t62 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t62 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t62 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t62 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t62 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t62 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t62 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t62 c k) ⊗ (T₂₈₆ k y z))) r → 10 ≤ r
hyp₂₈₆t62 {r} ρ = V₁₄-bound r (transport-mat C₂₈₆t62 L̂₂₈₆t62 R̂₂₈₆t62 B₁₄ eqB₂₈₆t62 (to-basis C₂₈₆t62 (leaf-coef B₂₈₆ A₂₈₆t62 C₂₈₆t62 eqA₂₈₆t62 ρ)))

--   型 63: rk = 1, e = 3, Sel = [39]（1 条）; 目标轨道 56（degenerate, 界 11）; 证书叶 1 片
A₂₈₆t63 : Fin 3 → Fin 4 → Trit
A₂₈₆t63 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₂₈₆t63 (fsuc fzero) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₂₈₆t63 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₆-bound。
L₂₈₆t63 : Mat₃
L₂₈₆t63 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₂₈₆t63 : Mat₃
R₂₈₆t63 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₂₈₆t63 : Mat₃
L̂₂₈₆t63 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₂₈₆t63 : Mat₃
R̂₂₈₆t63 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₂₈₆t63 : Fin 3 → Mat₃
C₂₈₆t63 k = (mm₃ L₂₈₆t63 (mm₃ (B₅₆ k) R₂₈₆t63))
eqA₂₈₆t63 : ∀ k i j → sumFin (λ l → (A₂₈₆t63 k l) ⊗ (B₂₈₆ l i j)) ≡ (C₂₈₆t63 k i j)
eqA₂₈₆t63 fzero fzero fzero = refl
eqA₂₈₆t63 fzero fzero (fsuc fzero) = refl
eqA₂₈₆t63 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 fzero (fsuc fzero) fzero = refl
eqA₂₈₆t63 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t63 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t63 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t63 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 (fsuc fzero) fzero fzero = refl
eqA₂₈₆t63 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₂₈₆t63 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₂₈₆t63 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t63 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t63 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t63 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₂₈₆t63 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 : ∀ k i j → (mm₃ (mm₃ L̂₂₈₆t63 (C₂₈₆t63 k)) R̂₂₈₆t63) i j ≡ (B₅₆ k i j)
eqB₂₈₆t63 fzero fzero fzero = refl
eqB₂₈₆t63 fzero fzero (fsuc fzero) = refl
eqB₂₈₆t63 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 fzero (fsuc fzero) fzero = refl
eqB₂₈₆t63 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t63 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t63 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t63 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 (fsuc fzero) fzero fzero = refl
eqB₂₈₆t63 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₂₈₆t63 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₂₈₆t63 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t63 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t63 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t63 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₂₈₆t63 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₂₈₆t63 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₂₈₆t63 c k) ⊗ (T₂₈₆ k y z))) r → 11 ≤ r
hyp₂₈₆t63 {r} ρ = V₅₆-bound r (transport-mat C₂₈₆t63 L̂₂₈₆t63 R̂₂₈₆t63 B₅₆ eqB₂₈₆t63 (to-basis C₂₈₆t63 (leaf-coef B₂₈₆ A₂₈₆t63 C₂₈₆t63 eqA₂₈₆t63 ρ)))

--------------------------------------------------------------------------------
-- §3 型表（NoTreeBuild.Build 的参数）; R5 + R6
--------------------------------------------------------------------------------

tyE : Fin 64 → ℕ
tyE fzero = 3
tyE (fsuc fzero) = 3
tyE (fsuc (fsuc fzero)) = 3
tyE (fsuc (fsuc (fsuc fzero))) = 3
tyE (fsuc (fsuc (fsuc (fsuc fzero)))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 3

tyA : ∀ t → Fin (tyE t) → Fin 4 → Trit
tyA fzero = A₂₈₆t0
tyA (fsuc fzero) = A₂₈₆t1
tyA (fsuc (fsuc fzero)) = A₂₈₆t2
tyA (fsuc (fsuc (fsuc fzero))) = A₂₈₆t3
tyA (fsuc (fsuc (fsuc (fsuc fzero)))) = A₂₈₆t4
tyA (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = A₂₈₆t5
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = A₂₈₆t6
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = A₂₈₆t7
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = A₂₈₆t8
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = A₂₈₆t9
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = A₂₈₆t10
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = A₂₈₆t11
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = A₂₈₆t12
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = A₂₈₆t13
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = A₂₈₆t14
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = A₂₈₆t15
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = A₂₈₆t16
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = A₂₈₆t17
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = A₂₈₆t18
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = A₂₈₆t19
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = A₂₈₆t20
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = A₂₈₆t21
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = A₂₈₆t22
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = A₂₈₆t23
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = A₂₈₆t24
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = A₂₈₆t25
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = A₂₈₆t26
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = A₂₈₆t27
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = A₂₈₆t28
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = A₂₈₆t29
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = A₂₈₆t30
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = A₂₈₆t31
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = A₂₈₆t32
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = A₂₈₆t33
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = A₂₈₆t34
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = A₂₈₆t35
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = A₂₈₆t36
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = A₂₈₆t37
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = A₂₈₆t38
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = A₂₈₆t39
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = A₂₈₆t40
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t41
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t42
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t43
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t44
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t45
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t46
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t47
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t48
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t49
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t50
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t51
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t52
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t53
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t54
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t55
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t56
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t57
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t58
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t59
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t60
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t61
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t62
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = A₂₈₆t63

-- Sel 表（布尔查表, 搜索热路径用）
sel₂₈₆ : Fin 64 → Fin 40 → Bool
sel₂₈₆ fzero = λ
  { fzero → true
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc fzero) = λ
  { fzero → false
  ; (fsuc fzero) → true
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc fzero)) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → true
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc fzero))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → true
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → true
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → true
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → true
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → true
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → true
  }
sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → true
  }

-- R5 + R6: Sel 恰等于被 A 零化的候选。每个型一条闭项: 内核把全部 40 格求值再比较。
sel-ok₂₈₆ : ∀ t q → sel₂₈₆ t q ≡ orth? (tyE t) 4 (tyA t) (ω₂₈₆ q)
sel-ok₂₈₆ fzero = tabEq 40 (sel₂₈₆ fzero) (λ q → orth? (tyE fzero) 4 (tyA fzero) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc fzero) = tabEq 40 (sel₂₈₆ (fsuc fzero)) (λ q → orth? (tyE (fsuc fzero)) 4 (tyA (fsuc fzero)) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc fzero)) = tabEq 40 (sel₂₈₆ (fsuc (fsuc fzero))) (λ q → orth? (tyE (fsuc (fsuc fzero))) 4 (tyA (fsuc (fsuc fzero))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc fzero))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc fzero)))) (λ q → orth? (tyE (fsuc (fsuc (fsuc fzero)))) 4 (tyA (fsuc (fsuc (fsuc fzero)))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero)))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc fzero))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc fzero))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc fzero))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl
sel-ok₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₂₈₆ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (ω₂₈₆ q)) refl

tyHB : Fin 64 → ℕ
tyHB fzero = 11
tyHB (fsuc fzero) = 11
tyHB (fsuc (fsuc fzero)) = 12
tyHB (fsuc (fsuc (fsuc fzero))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc fzero)))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) = 12
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 11

tyHyp : ∀ t {r} → RankLE (Fin (tyE t)) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → tyA t c k ⊗ T₂₈₆ k y z)) r → tyHB t ≤ r
tyHyp fzero = hyp₂₈₆t0
tyHyp (fsuc fzero) = hyp₂₈₆t1
tyHyp (fsuc (fsuc fzero)) = hyp₂₈₆t2
tyHyp (fsuc (fsuc (fsuc fzero))) = hyp₂₈₆t3
tyHyp (fsuc (fsuc (fsuc (fsuc fzero)))) = hyp₂₈₆t4
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = hyp₂₈₆t5
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = hyp₂₈₆t6
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = hyp₂₈₆t7
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = hyp₂₈₆t8
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = hyp₂₈₆t9
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = hyp₂₈₆t10
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = hyp₂₈₆t11
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = hyp₂₈₆t12
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = hyp₂₈₆t13
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = hyp₂₈₆t14
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = hyp₂₈₆t15
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = hyp₂₈₆t16
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = hyp₂₈₆t17
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = hyp₂₈₆t18
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = hyp₂₈₆t19
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = hyp₂₈₆t20
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = hyp₂₈₆t21
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = hyp₂₈₆t22
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = hyp₂₈₆t23
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = hyp₂₈₆t24
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = hyp₂₈₆t25
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = hyp₂₈₆t26
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = hyp₂₈₆t27
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = hyp₂₈₆t28
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = hyp₂₈₆t29
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = hyp₂₈₆t30
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = hyp₂₈₆t31
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = hyp₂₈₆t32
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = hyp₂₈₆t33
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = hyp₂₈₆t34
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = hyp₂₈₆t35
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = hyp₂₈₆t36
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t37
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t38
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t39
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t40
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t41
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t42
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t43
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t44
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t45
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t46
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t47
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t48
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t49
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t50
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t51
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t52
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t53
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t54
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t55
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t56
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t57
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t58
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t59
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t60
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t61
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t62
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = hyp₂₈₆t63

