{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Entry151Data — 轨道 151（d = 4, 界 12）的「不存树」条目数据（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。
-- 校准计划 .zcode/plans/plan-calib-151-286.md 的步骤 2; 构造器是 NoTreeBuild.Build, 检查件是 CheckEntry151。
--
-- 数学背景
--   证书里的一条 backtracking 条目: 约束行 R（5 条）的零空间 V（d = 4）, 基 B, 候选 ω = V* 的 40 个射影方向（V 的坐标）。
--   型 = 证书叶子拾起的候选方向张成的子空间 U; 叶子的泛函 A 是 U 的零化子的基; Sel = 落在 U 里的候选; 界 hb。
--   这一条: 证书叶 1577 片, 压成 47 个型（e = 1 的 0 个; 界的分布 (e, hb) → 型数 {(2, 6): 4, (2, 9): 3, (3, 9): 7, (3, 11): 33}）; 目标轨道 [6, 12, 22, 37, 42, 52, 54, 59, 61]; 有转置的块 0 个。
--   内核树应由构造器复原成 636 个节点 / 1577 片叶子 / 最深 9（Python 模拟, 登记在 expected_readings.py; CheckEntry151 对账）。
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
--   · 这是生成的数据, 不打算手读; 要读的话从 CheckEntry151 的定理往上走。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Entry151Data where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₆; V₆-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₁₂; V₁₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3GF3 using (B₂₂; V₂₂-bound′)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3 using (B₃₇; V₃₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3FlatGF3 using (B₄₂; V₄₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₅₂; V₅₂-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₅₄; V₅₄-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₅₉; V₅₉-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3DegenerateGF3 using (B₆₁; V₆₁-bound)
open import MatN using (mmN)
open import NoTreeBuild using (orth?; tabEq)

--------------------------------------------------------------------------------
-- §1 条目: 约束行、基、候选、覆盖; R1 / R2 / R3
--------------------------------------------------------------------------------

-- 约束行（证书里这条轨道的 5 条约束; 行主序 3i + j）
R₁₅₁ : Fin 5 → Fin 9 → Trit
R₁₅₁ fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₁₅₁ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₁₅₁ (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₁₅₁ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₁ }

-- V 的基（约束行的零空间; lin3.nullspace 的基）
B₁₅₁ : Fin 4 → Mat₃
B₁₅₁ fzero i j = (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))
B₁₅₁ (fsuc fzero) i j = (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))
B₁₅₁ (fsuc (fsuc fzero)) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₁₅₁ (fsuc (fsuc (fsuc fzero))) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))

T₁₅₁ : Fin 4 → Pos 3 → Out 3 → Trit
T₁₅₁ = ix B₁₅₁

-- 40 条候选限制到 V 上的泛函（V 的坐标）
ω₁₅₁ : Fin 40 → Fin 4 → Trit
ω₁₅₁ fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
ω₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }

-- 基张量摊平成 9 维向量
flatB₁₅₁ : Fin 4 → Fin 9 → Trit
flatB₁₅₁ fzero fzero = B₁₅₁ fzero fzero fzero
flatB₁₅₁ fzero (fsuc fzero) = B₁₅₁ fzero fzero (fsuc fzero)
flatB₁₅₁ fzero (fsuc (fsuc fzero)) = B₁₅₁ fzero fzero (fsuc (fsuc fzero))
flatB₁₅₁ fzero (fsuc (fsuc (fsuc fzero))) = B₁₅₁ fzero (fsuc fzero) fzero
flatB₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = B₁₅₁ fzero (fsuc fzero) (fsuc fzero)
flatB₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₁₅₁ fzero (fsuc fzero) (fsuc (fsuc fzero))
flatB₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₁₅₁ fzero (fsuc (fsuc fzero)) fzero
flatB₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₁₅₁ fzero (fsuc (fsuc fzero)) (fsuc fzero)
flatB₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₁₅₁ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc fzero) fzero = B₁₅₁ (fsuc fzero) fzero fzero
flatB₁₅₁ (fsuc fzero) (fsuc fzero) = B₁₅₁ (fsuc fzero) fzero (fsuc fzero)
flatB₁₅₁ (fsuc fzero) (fsuc (fsuc fzero)) = B₁₅₁ (fsuc fzero) fzero (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = B₁₅₁ (fsuc fzero) (fsuc fzero) fzero
flatB₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₁₅₁ (fsuc fzero) (fsuc fzero) (fsuc fzero)
flatB₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₁₅₁ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₁₅₁ (fsuc fzero) (fsuc (fsuc fzero)) fzero
flatB₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₁₅₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₁₅₁ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc (fsuc fzero)) fzero = B₁₅₁ (fsuc (fsuc fzero)) fzero fzero
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc fzero) = B₁₅₁ (fsuc (fsuc fzero)) fzero (fsuc fzero)
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = B₁₅₁ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = B₁₅₁ (fsuc (fsuc fzero)) (fsuc fzero) fzero
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₁₅₁ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero)
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₁₅₁ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) fzero = B₁₅₁ (fsuc (fsuc (fsuc fzero))) fzero fzero
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero)
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero)
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero))
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))

-- R1: 每条约束行与每个基张量正交（20 条闭等式）
rows-orth₁₅₁ : ∀ t k → sumFin (λ q → R₁₅₁ t q ⊗ flatB₁₅₁ k q) ≡ T₀
rows-orth₁₅₁ fzero fzero = refl
rows-orth₁₅₁ fzero (fsuc fzero) = refl
rows-orth₁₅₁ fzero (fsuc (fsuc fzero)) = refl
rows-orth₁₅₁ fzero (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₁₅₁ (fsuc fzero) fzero = refl
rows-orth₁₅₁ (fsuc fzero) (fsuc fzero) = refl
rows-orth₁₅₁ (fsuc fzero) (fsuc (fsuc fzero)) = refl
rows-orth₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₁₅₁ (fsuc (fsuc fzero)) fzero = refl
rows-orth₁₅₁ (fsuc (fsuc fzero)) (fsuc fzero) = refl
rows-orth₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
rows-orth₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc fzero))) fzero = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
rows-orth₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl

-- 9×9 的堆叠矩阵 M = [R; B]（前 5 行是约束行, 后 4 行是基张量）与它的逆
M₁₅₁ : Fin 9 → Fin 9 → Trit
M₁₅₁ fzero q = R₁₅₁ fzero q
M₁₅₁ (fsuc fzero) q = R₁₅₁ (fsuc fzero) q
M₁₅₁ (fsuc (fsuc fzero)) q = R₁₅₁ (fsuc (fsuc fzero)) q
M₁₅₁ (fsuc (fsuc (fsuc fzero))) q = R₁₅₁ (fsuc (fsuc (fsuc fzero))) q
M₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) q = R₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) q
M₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) q = flatB₁₅₁ fzero q
M₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) q = flatB₁₅₁ (fsuc fzero) q
M₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) q = flatB₁₅₁ (fsuc (fsuc fzero)) q
M₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) q = flatB₁₅₁ (fsuc (fsuc (fsuc fzero))) q

Minv₁₅₁ : Fin 9 → Fin 9 → Trit
Minv₁₅₁ fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₁₅₁ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₁₅₁ (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₁₅₁ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₁ }
Minv₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }

-- R2: M·Minv ≡ I（81 条闭等式）⟹ 约束行的秩是 5、基张量线性无关、基张量落在零空间里 ⟹ 基张量张成零空间
basis-full₁₅₁ : ∀ p q → mmN 9 9 9 M₁₅₁ Minv₁₅₁ p q ≡ δc p q
basis-full₁₅₁ fzero fzero = refl
basis-full₁₅₁ fzero (fsuc fzero) = refl
basis-full₁₅₁ fzero (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ fzero (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc fzero) fzero = refl
basis-full₁₅₁ (fsuc fzero) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc fzero) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) fzero = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) fzero = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

-- R3: 覆盖表——80 个非零向量各自与哪条候选成比例
az₁₅₁ : ∀ (a : Fin 4 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → (a (fsuc (fsuc fzero))) ≡ T₀ → (a (fsuc (fsuc (fsuc fzero)))) ≡ T₀ → ∀ k → (a k) ≡ T₀
az₁₅₁ a e₀ e₁ e₂ e₃ fzero = e₀
az₁₅₁ a e₀ e₁ e₂ e₃ (fsuc fzero) = e₁
az₁₅₁ a e₀ e₁ e₂ e₃ (fsuc (fsuc fzero)) = e₂
az₁₅₁ a e₀ e₁ e₂ e₃ (fsuc (fsuc (fsuc fzero))) = e₃

go₁₅₁ : (a₀ : Trit) (a₁ : Trit) (a₂ : Trit) (a₃ : Trit) → ∀ (a : Fin 4 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ → (a (fsuc (fsuc fzero))) ≡ a₂ → (a (fsuc (fsuc (fsuc fzero)))) ≡ a₃ →
  Σ (Fin 4) (λ k → (a k) ≢ T₀) → Σ (Fin 40) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₅₁ i k))))
go₁₅₁ T₀ T₀ T₀ T₀ a e₀ e₁ e₂ e₃ (k , hk) = ⊥-elim (hk (az₁₅₁ a e₀ e₁ e₂ e₃ k))
go₁₅₁ T₀ T₀ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₀ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₀ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₀ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₀ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₀ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₀ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₀ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc fzero) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₁ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc fzero) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₀ T₂ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₀ T₀ a e₀ e₁ e₂ e₃ _ = (fzero , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₀ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc fzero)) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₁ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₁ T₂ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₀ T₀ a e₀ e₁ e₂ e₃ _ = (fzero , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₀ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₁ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₀ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc fzero)) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₀ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₀ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₁ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₁ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₁ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₂ T₀ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₂ T₁ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })
go₁₅₁ T₂ T₂ T₂ T₂ a e₀ e₁ e₂ e₃ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl ; (fsuc (fsuc (fsuc fzero))) → trans e₃ refl })

cov₁₅₁ : ∀ (a : Fin 4 → Trit) → Σ (Fin 4) (λ k → (a k) ≢ T₀) → Σ (Fin 40) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₁₅₁ i k))))
cov₁₅₁ a (k , hk) = go₁₅₁ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) (a (fsuc (fsuc (fsuc fzero)))) a refl refl refl refl (k , hk)

--------------------------------------------------------------------------------
-- §2 型（47 个; 次序 = 证书里首次出现的次序, 搜索按这个次序试）: 泛函 A、Sel、界 hb、假设 hyp; R4–R7
--------------------------------------------------------------------------------

--   型 0: rk = 1, e = 3, Sel = [0]（1 条）; 目标轨道 22（degenerate, 界 9）; 证书叶 212 片
A₁₅₁t0 : Fin 3 → Fin 4 → Trit
A₁₅₁t0 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t0 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t0 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₂₂-bound′。
L₁₅₁t0 : Mat₃
L₁₅₁t0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t0 : Mat₃
R₁₅₁t0 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t0 : Mat₃
L̂₁₅₁t0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t0 : Mat₃
R̂₁₅₁t0 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t0 : Fin 3 → Mat₃
C₁₅₁t0 k = (mm₃ L₁₅₁t0 (mm₃ (B₂₂ k) R₁₅₁t0))
eqA₁₅₁t0 : ∀ k i j → sumFin (λ l → (A₁₅₁t0 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t0 k i j)
eqA₁₅₁t0 fzero fzero fzero = refl
eqA₁₅₁t0 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t0 (C₁₅₁t0 k)) R̂₁₅₁t0) i j ≡ (B₂₂ k i j)
eqB₁₅₁t0 fzero fzero fzero = refl
eqB₁₅₁t0 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t0 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t0 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t0 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t0 {r} ρ = V₂₂-bound′ r (transport-mat C₁₅₁t0 L̂₁₅₁t0 R̂₁₅₁t0 B₂₂ eqB₁₅₁t0 (to-basis C₁₅₁t0 (leaf-coef B₁₅₁ A₁₅₁t0 C₁₅₁t0 eqA₁₅₁t0 ρ)))

--   型 1: rk = 1, e = 3, Sel = [1]（1 条）; 目标轨道 37（backtracking, 界 11）; 证书叶 212 片
A₁₅₁t1 : Fin 3 → Fin 4 → Trit
A₁₅₁t1 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t1 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t1 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₃₇-bound。
L₁₅₁t1 : Mat₃
L₁₅₁t1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t1 : Mat₃
R₁₅₁t1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t1 : Mat₃
L̂₁₅₁t1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t1 : Mat₃
R̂₁₅₁t1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t1 : Fin 3 → Mat₃
C₁₅₁t1 k = (mm₃ L₁₅₁t1 (mm₃ (B₃₇ k) R₁₅₁t1))
eqA₁₅₁t1 : ∀ k i j → sumFin (λ l → (A₁₅₁t1 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t1 k i j)
eqA₁₅₁t1 fzero fzero fzero = refl
eqA₁₅₁t1 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t1 (C₁₅₁t1 k)) R̂₁₅₁t1) i j ≡ (B₃₇ k i j)
eqB₁₅₁t1 fzero fzero fzero = refl
eqB₁₅₁t1 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t1 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t1 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t1 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t1 {r} ρ = V₃₇-bound r (transport-mat C₁₅₁t1 L̂₁₅₁t1 R̂₁₅₁t1 B₃₇ eqB₁₅₁t1 (to-basis C₁₅₁t1 (leaf-coef B₁₅₁ A₁₅₁t1 C₁₅₁t1 eqA₁₅₁t1 ρ)))

--   型 2: rk = 1, e = 3, Sel = [2]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 212 片
A₁₅₁t2 : Fin 3 → Fin 4 → Trit
A₁₅₁t2 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t2 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t2 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t2 : Mat₃
L₁₅₁t2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t2 : Mat₃
R₁₅₁t2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t2 : Mat₃
L̂₁₅₁t2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t2 : Mat₃
R̂₁₅₁t2 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t2 : Fin 3 → Mat₃
C₁₅₁t2 k = (mm₃ L₁₅₁t2 (mm₃ (B₅₂ k) R₁₅₁t2))
eqA₁₅₁t2 : ∀ k i j → sumFin (λ l → (A₁₅₁t2 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t2 k i j)
eqA₁₅₁t2 fzero fzero fzero = refl
eqA₁₅₁t2 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t2 (C₁₅₁t2 k)) R̂₁₅₁t2) i j ≡ (B₅₂ k i j)
eqB₁₅₁t2 fzero fzero fzero = refl
eqB₁₅₁t2 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t2 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t2 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t2 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t2 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t2 L̂₁₅₁t2 R̂₁₅₁t2 B₅₂ eqB₁₅₁t2 (to-basis C₁₅₁t2 (leaf-coef B₁₅₁ A₁₅₁t2 C₁₅₁t2 eqA₁₅₁t2 ρ)))

--   型 3: rk = 1, e = 3, Sel = [3]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 212 片
A₁₅₁t3 : Fin 3 → Fin 4 → Trit
A₁₅₁t3 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t3 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t3 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t3 : Mat₃
L₁₅₁t3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t3 : Mat₃
R₁₅₁t3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t3 : Mat₃
L̂₁₅₁t3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t3 : Mat₃
R̂₁₅₁t3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t3 : Fin 3 → Mat₃
C₁₅₁t3 k = (mm₃ L₁₅₁t3 (mm₃ (B₅₂ k) R₁₅₁t3))
eqA₁₅₁t3 : ∀ k i j → sumFin (λ l → (A₁₅₁t3 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t3 k i j)
eqA₁₅₁t3 fzero fzero fzero = refl
eqA₁₅₁t3 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t3 (C₁₅₁t3 k)) R̂₁₅₁t3) i j ≡ (B₅₂ k i j)
eqB₁₅₁t3 fzero fzero fzero = refl
eqB₁₅₁t3 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t3 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t3 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t3 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t3 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t3 L̂₁₅₁t3 R̂₁₅₁t3 B₅₂ eqB₁₅₁t3 (to-basis C₁₅₁t3 (leaf-coef B₁₅₁ A₁₅₁t3 C₁₅₁t3 eqA₁₅₁t3 ρ)))

--   型 4: rk = 1, e = 3, Sel = [4]（1 条）; 目标轨道 42（flatten, 界 9）; 证书叶 34 片
A₁₅₁t4 : Fin 3 → Fin 4 → Trit
A₁₅₁t4 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t4 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t4 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₂-bound。
L₁₅₁t4 : Mat₃
L₁₅₁t4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t4 : Mat₃
R₁₅₁t4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t4 : Mat₃
L̂₁₅₁t4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t4 : Mat₃
R̂₁₅₁t4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t4 : Fin 3 → Mat₃
C₁₅₁t4 k = (mm₃ L₁₅₁t4 (mm₃ (B₄₂ k) R₁₅₁t4))
eqA₁₅₁t4 : ∀ k i j → sumFin (λ l → (A₁₅₁t4 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t4 k i j)
eqA₁₅₁t4 fzero fzero fzero = refl
eqA₁₅₁t4 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t4 (C₁₅₁t4 k)) R̂₁₅₁t4) i j ≡ (B₄₂ k i j)
eqB₁₅₁t4 fzero fzero fzero = refl
eqB₁₅₁t4 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t4 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t4 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t4 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t4 {r} ρ = V₄₂-bound r (transport-mat C₁₅₁t4 L̂₁₅₁t4 R̂₁₅₁t4 B₄₂ eqB₁₅₁t4 (to-basis C₁₅₁t4 (leaf-coef B₁₅₁ A₁₅₁t4 C₁₅₁t4 eqA₁₅₁t4 ρ)))

--   型 5: rk = 1, e = 3, Sel = [5]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 106 片
A₁₅₁t5 : Fin 3 → Fin 4 → Trit
A₁₅₁t5 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t5 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t5 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t5 : Mat₃
L₁₅₁t5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t5 : Mat₃
R₁₅₁t5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t5 : Mat₃
L̂₁₅₁t5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t5 : Mat₃
R̂₁₅₁t5 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t5 : Fin 3 → Mat₃
C₁₅₁t5 k = (mm₃ L₁₅₁t5 (mm₃ (B₅₄ k) R₁₅₁t5))
eqA₁₅₁t5 : ∀ k i j → sumFin (λ l → (A₁₅₁t5 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t5 k i j)
eqA₁₅₁t5 fzero fzero fzero = refl
eqA₁₅₁t5 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t5 (C₁₅₁t5 k)) R̂₁₅₁t5) i j ≡ (B₅₄ k i j)
eqB₁₅₁t5 fzero fzero fzero = refl
eqB₁₅₁t5 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t5 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t5 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t5 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t5 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t5 L̂₁₅₁t5 R̂₁₅₁t5 B₅₄ eqB₁₅₁t5 (to-basis C₁₅₁t5 (leaf-coef B₁₅₁ A₁₅₁t5 C₁₅₁t5 eqA₁₅₁t5 ρ)))

--   型 6: rk = 1, e = 3, Sel = [6]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 106 片
A₁₅₁t6 : Fin 3 → Fin 4 → Trit
A₁₅₁t6 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t6 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t6 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t6 : Mat₃
L₁₅₁t6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t6 : Mat₃
R₁₅₁t6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t6 : Mat₃
L̂₁₅₁t6 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t6 : Mat₃
R̂₁₅₁t6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t6 : Fin 3 → Mat₃
C₁₅₁t6 k = (mm₃ L₁₅₁t6 (mm₃ (B₅₄ k) R₁₅₁t6))
eqA₁₅₁t6 : ∀ k i j → sumFin (λ l → (A₁₅₁t6 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t6 k i j)
eqA₁₅₁t6 fzero fzero fzero = refl
eqA₁₅₁t6 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t6 (C₁₅₁t6 k)) R̂₁₅₁t6) i j ≡ (B₅₄ k i j)
eqB₁₅₁t6 fzero fzero fzero = refl
eqB₁₅₁t6 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t6 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t6 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t6 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t6 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t6 L̂₁₅₁t6 R̂₁₅₁t6 B₅₄ eqB₁₅₁t6 (to-basis C₁₅₁t6 (leaf-coef B₁₅₁ A₁₅₁t6 C₁₅₁t6 eqA₁₅₁t6 ρ)))

--   型 7: rk = 1, e = 3, Sel = [7]（1 条）; 目标轨道 42（flatten, 界 9）; 证书叶 17 片
A₁₅₁t7 : Fin 3 → Fin 4 → Trit
A₁₅₁t7 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t7 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t7 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₂-bound。
L₁₅₁t7 : Mat₃
L₁₅₁t7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t7 : Mat₃
R₁₅₁t7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t7 : Mat₃
L̂₁₅₁t7 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t7 : Mat₃
R̂₁₅₁t7 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t7 : Fin 3 → Mat₃
C₁₅₁t7 k = (mm₃ L₁₅₁t7 (mm₃ (B₄₂ k) R₁₅₁t7))
eqA₁₅₁t7 : ∀ k i j → sumFin (λ l → (A₁₅₁t7 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t7 k i j)
eqA₁₅₁t7 fzero fzero fzero = refl
eqA₁₅₁t7 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t7 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t7 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t7 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t7 (C₁₅₁t7 k)) R̂₁₅₁t7) i j ≡ (B₄₂ k i j)
eqB₁₅₁t7 fzero fzero fzero = refl
eqB₁₅₁t7 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t7 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t7 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t7 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t7 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t7 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t7 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t7 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t7 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t7 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t7 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t7 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t7 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t7 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t7 {r} ρ = V₄₂-bound r (transport-mat C₁₅₁t7 L̂₁₅₁t7 R̂₁₅₁t7 B₄₂ eqB₁₅₁t7 (to-basis C₁₅₁t7 (leaf-coef B₁₅₁ A₁₅₁t7 C₁₅₁t7 eqA₁₅₁t7 ρ)))

--   型 8: rk = 1, e = 3, Sel = [8]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 53 片
A₁₅₁t8 : Fin 3 → Fin 4 → Trit
A₁₅₁t8 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t8 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t8 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t8 : Mat₃
L₁₅₁t8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t8 : Mat₃
R₁₅₁t8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t8 : Mat₃
L̂₁₅₁t8 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t8 : Mat₃
R̂₁₅₁t8 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t8 : Fin 3 → Mat₃
C₁₅₁t8 k = (mm₃ L₁₅₁t8 (mm₃ (B₅₄ k) R₁₅₁t8))
eqA₁₅₁t8 : ∀ k i j → sumFin (λ l → (A₁₅₁t8 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t8 k i j)
eqA₁₅₁t8 fzero fzero fzero = refl
eqA₁₅₁t8 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t8 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t8 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t8 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t8 (C₁₅₁t8 k)) R̂₁₅₁t8) i j ≡ (B₅₄ k i j)
eqB₁₅₁t8 fzero fzero fzero = refl
eqB₁₅₁t8 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t8 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t8 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t8 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t8 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t8 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t8 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t8 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t8 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t8 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t8 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t8 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t8 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t8 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t8 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t8 L̂₁₅₁t8 R̂₁₅₁t8 B₅₄ eqB₁₅₁t8 (to-basis C₁₅₁t8 (leaf-coef B₁₅₁ A₁₅₁t8 C₁₅₁t8 eqA₁₅₁t8 ρ)))

--   型 9: rk = 1, e = 3, Sel = [9]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 53 片
A₁₅₁t9 : Fin 3 → Fin 4 → Trit
A₁₅₁t9 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t9 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t9 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t9 : Mat₃
L₁₅₁t9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t9 : Mat₃
R₁₅₁t9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t9 : Mat₃
L̂₁₅₁t9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t9 : Mat₃
R̂₁₅₁t9 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t9 : Fin 3 → Mat₃
C₁₅₁t9 k = (mm₃ L₁₅₁t9 (mm₃ (B₅₄ k) R₁₅₁t9))
eqA₁₅₁t9 : ∀ k i j → sumFin (λ l → (A₁₅₁t9 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t9 k i j)
eqA₁₅₁t9 fzero fzero fzero = refl
eqA₁₅₁t9 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t9 (C₁₅₁t9 k)) R̂₁₅₁t9) i j ≡ (B₅₄ k i j)
eqB₁₅₁t9 fzero fzero fzero = refl
eqB₁₅₁t9 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t9 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t9 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t9 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t9 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t9 L̂₁₅₁t9 R̂₁₅₁t9 B₅₄ eqB₁₅₁t9 (to-basis C₁₅₁t9 (leaf-coef B₁₅₁ A₁₅₁t9 C₁₅₁t9 eqA₁₅₁t9 ρ)))

--   型 10: rk = 2, e = 2, Sel = [1, 4, 7, 10]（4 条）; 目标轨道 6（flatten, 界 6）; 证书叶 1 片
A₁₅₁t10 : Fin 2 → Fin 4 → Trit
A₁₅₁t10 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t10 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆-bound。
L₁₅₁t10 : Mat₃
L₁₅₁t10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t10 : Mat₃
R₁₅₁t10 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t10 : Mat₃
L̂₁₅₁t10 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t10 : Mat₃
R̂₁₅₁t10 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₁₅₁t10 : Fin 2 → Mat₃
C₁₅₁t10 k = (mm₃ L₁₅₁t10 (mm₃ (B₆ k) R₁₅₁t10))
eqA₁₅₁t10 : ∀ k i j → sumFin (λ l → (A₁₅₁t10 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t10 k i j)
eqA₁₅₁t10 fzero fzero fzero = refl
eqA₁₅₁t10 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t10 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t10 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t10 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t10 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t10 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t10 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t10 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t10 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t10 (C₁₅₁t10 k)) R̂₁₅₁t10) i j ≡ (B₆ k i j)
eqB₁₅₁t10 fzero fzero fzero = refl
eqB₁₅₁t10 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t10 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t10 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t10 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t10 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t10 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t10 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t10 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t10 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t10 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t10 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t10 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t10 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t10 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t10 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t10 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t10 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t10 c k) ⊗ (T₁₅₁ k y z))) r → 6 ≤ r
hyp₁₅₁t10 {r} ρ = V₆-bound r (transport-mat C₁₅₁t10 L̂₁₅₁t10 R̂₁₅₁t10 B₆ eqB₁₅₁t10 (to-basis C₁₅₁t10 (leaf-coef B₁₅₁ A₁₅₁t10 C₁₅₁t10 eqA₁₅₁t10 ρ)))

--   型 11: rk = 1, e = 3, Sel = [10]（1 条）; 目标轨道 42（flatten, 界 9）; 证书叶 8 片
A₁₅₁t11 : Fin 3 → Fin 4 → Trit
A₁₅₁t11 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t11 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t11 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₂-bound。
L₁₅₁t11 : Mat₃
L₁₅₁t11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t11 : Mat₃
R₁₅₁t11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t11 : Mat₃
L̂₁₅₁t11 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t11 : Mat₃
R̂₁₅₁t11 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t11 : Fin 3 → Mat₃
C₁₅₁t11 k = (mm₃ L₁₅₁t11 (mm₃ (B₄₂ k) R₁₅₁t11))
eqA₁₅₁t11 : ∀ k i j → sumFin (λ l → (A₁₅₁t11 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t11 k i j)
eqA₁₅₁t11 fzero fzero fzero = refl
eqA₁₅₁t11 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t11 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t11 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t11 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t11 (C₁₅₁t11 k)) R̂₁₅₁t11) i j ≡ (B₄₂ k i j)
eqB₁₅₁t11 fzero fzero fzero = refl
eqB₁₅₁t11 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t11 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t11 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t11 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t11 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t11 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t11 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t11 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t11 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t11 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t11 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t11 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t11 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t11 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t11 {r} ρ = V₄₂-bound r (transport-mat C₁₅₁t11 L̂₁₅₁t11 R̂₁₅₁t11 B₄₂ eqB₁₅₁t11 (to-basis C₁₅₁t11 (leaf-coef B₁₅₁ A₁₅₁t11 C₁₅₁t11 eqA₁₅₁t11 ρ)))

--   型 12: rk = 1, e = 3, Sel = [11]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 27 片
A₁₅₁t12 : Fin 3 → Fin 4 → Trit
A₁₅₁t12 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t12 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t12 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t12 : Mat₃
L₁₅₁t12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t12 : Mat₃
R₁₅₁t12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t12 : Mat₃
L̂₁₅₁t12 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t12 : Mat₃
R̂₁₅₁t12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t12 : Fin 3 → Mat₃
C₁₅₁t12 k = (mm₃ L₁₅₁t12 (mm₃ (B₅₄ k) R₁₅₁t12))
eqA₁₅₁t12 : ∀ k i j → sumFin (λ l → (A₁₅₁t12 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t12 k i j)
eqA₁₅₁t12 fzero fzero fzero = refl
eqA₁₅₁t12 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t12 (C₁₅₁t12 k)) R̂₁₅₁t12) i j ≡ (B₅₄ k i j)
eqB₁₅₁t12 fzero fzero fzero = refl
eqB₁₅₁t12 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t12 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t12 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t12 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t12 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t12 L̂₁₅₁t12 R̂₁₅₁t12 B₅₄ eqB₁₅₁t12 (to-basis C₁₅₁t12 (leaf-coef B₁₅₁ A₁₅₁t12 C₁₅₁t12 eqA₁₅₁t12 ρ)))

--   型 13: rk = 1, e = 3, Sel = [12]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 27 片
A₁₅₁t13 : Fin 3 → Fin 4 → Trit
A₁₅₁t13 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t13 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t13 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t13 : Mat₃
L₁₅₁t13 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t13 : Mat₃
R₁₅₁t13 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t13 : Mat₃
L̂₁₅₁t13 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t13 : Mat₃
R̂₁₅₁t13 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t13 : Fin 3 → Mat₃
C₁₅₁t13 k = (mm₃ L₁₅₁t13 (mm₃ (B₅₄ k) R₁₅₁t13))
eqA₁₅₁t13 : ∀ k i j → sumFin (λ l → (A₁₅₁t13 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t13 k i j)
eqA₁₅₁t13 fzero fzero fzero = refl
eqA₁₅₁t13 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t13 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t13 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t13 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t13 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t13 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t13 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t13 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t13 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t13 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t13 (C₁₅₁t13 k)) R̂₁₅₁t13) i j ≡ (B₅₄ k i j)
eqB₁₅₁t13 fzero fzero fzero = refl
eqB₁₅₁t13 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t13 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t13 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t13 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t13 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t13 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t13 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t13 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t13 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t13 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t13 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t13 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t13 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t13 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t13 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t13 L̂₁₅₁t13 R̂₁₅₁t13 B₅₄ eqB₁₅₁t13 (to-basis C₁₅₁t13 (leaf-coef B₁₅₁ A₁₅₁t13 C₁₅₁t13 eqA₁₅₁t13 ρ)))

--   型 14: rk = 1, e = 3, Sel = [13]（1 条）; 目标轨道 37（backtracking, 界 11）; 证书叶 27 片
A₁₅₁t14 : Fin 3 → Fin 4 → Trit
A₁₅₁t14 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t14 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t14 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₃₇-bound。
L₁₅₁t14 : Mat₃
L₁₅₁t14 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₁₅₁t14 : Mat₃
R₁₅₁t14 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₁₅₁t14 : Mat₃
L̂₁₅₁t14 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t14 : Mat₃
R̂₁₅₁t14 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t14 : Fin 3 → Mat₃
C₁₅₁t14 k = (mm₃ L₁₅₁t14 (mm₃ (B₃₇ k) R₁₅₁t14))
eqA₁₅₁t14 : ∀ k i j → sumFin (λ l → (A₁₅₁t14 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t14 k i j)
eqA₁₅₁t14 fzero fzero fzero = refl
eqA₁₅₁t14 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t14 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t14 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t14 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t14 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t14 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t14 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t14 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t14 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t14 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t14 (C₁₅₁t14 k)) R̂₁₅₁t14) i j ≡ (B₃₇ k i j)
eqB₁₅₁t14 fzero fzero fzero = refl
eqB₁₅₁t14 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t14 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t14 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t14 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t14 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t14 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t14 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t14 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t14 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t14 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t14 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t14 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t14 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t14 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t14 {r} ρ = V₃₇-bound r (transport-mat C₁₅₁t14 L̂₁₅₁t14 R̂₁₅₁t14 B₃₇ eqB₁₅₁t14 (to-basis C₁₅₁t14 (leaf-coef B₁₅₁ A₁₅₁t14 C₁₅₁t14 eqA₁₅₁t14 ρ)))

--   型 15: rk = 1, e = 3, Sel = [14]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 27 片
A₁₅₁t15 : Fin 3 → Fin 4 → Trit
A₁₅₁t15 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t15 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t15 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t15 : Mat₃
L₁₅₁t15 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t15 : Mat₃
R₁₅₁t15 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t15 : Mat₃
L̂₁₅₁t15 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₁₅₁t15 : Mat₃
R̂₁₅₁t15 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t15 : Fin 3 → Mat₃
C₁₅₁t15 k = (mm₃ L₁₅₁t15 (mm₃ (B₅₂ k) R₁₅₁t15))
eqA₁₅₁t15 : ∀ k i j → sumFin (λ l → (A₁₅₁t15 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t15 k i j)
eqA₁₅₁t15 fzero fzero fzero = refl
eqA₁₅₁t15 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t15 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t15 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t15 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t15 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t15 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t15 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t15 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t15 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t15 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t15 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t15 (C₁₅₁t15 k)) R̂₁₅₁t15) i j ≡ (B₅₂ k i j)
eqB₁₅₁t15 fzero fzero fzero = refl
eqB₁₅₁t15 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t15 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t15 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t15 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t15 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t15 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t15 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t15 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t15 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t15 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t15 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t15 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t15 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t15 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t15 L̂₁₅₁t15 R̂₁₅₁t15 B₅₂ eqB₁₅₁t15 (to-basis C₁₅₁t15 (leaf-coef B₁₅₁ A₁₅₁t15 C₁₅₁t15 eqA₁₅₁t15 ρ)))

--   型 16: rk = 1, e = 3, Sel = [15]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 27 片
A₁₅₁t16 : Fin 3 → Fin 4 → Trit
A₁₅₁t16 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t16 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t16 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t16 : Mat₃
L₁₅₁t16 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t16 : Mat₃
R₁₅₁t16 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t16 : Mat₃
L̂₁₅₁t16 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R̂₁₅₁t16 : Mat₃
R̂₁₅₁t16 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t16 : Fin 3 → Mat₃
C₁₅₁t16 k = (mm₃ L₁₅₁t16 (mm₃ (B₅₂ k) R₁₅₁t16))
eqA₁₅₁t16 : ∀ k i j → sumFin (λ l → (A₁₅₁t16 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t16 k i j)
eqA₁₅₁t16 fzero fzero fzero = refl
eqA₁₅₁t16 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t16 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t16 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t16 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t16 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t16 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t16 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t16 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t16 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t16 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t16 (C₁₅₁t16 k)) R̂₁₅₁t16) i j ≡ (B₅₂ k i j)
eqB₁₅₁t16 fzero fzero fzero = refl
eqB₁₅₁t16 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t16 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t16 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t16 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t16 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t16 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t16 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t16 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t16 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t16 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t16 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t16 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t16 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t16 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t16 L̂₁₅₁t16 R̂₁₅₁t16 B₅₂ eqB₁₅₁t16 (to-basis C₁₅₁t16 (leaf-coef B₁₅₁ A₁₅₁t16 C₁₅₁t16 eqA₁₅₁t16 ρ)))

--   型 17: rk = 2, e = 2, Sel = [4, 16, 25, 34]（4 条）; 目标轨道 12（flatten, 界 9）; 证书叶 70 片
A₁₅₁t17 : Fin 2 → Fin 4 → Trit
A₁₅₁t17 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t17 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₂-bound。
L₁₅₁t17 : Mat₃
L₁₅₁t17 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₁₅₁t17 : Mat₃
R₁₅₁t17 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t17 : Mat₃
L̂₁₅₁t17 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t17 : Mat₃
R̂₁₅₁t17 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t17 : Fin 2 → Mat₃
C₁₅₁t17 k = (mm₃ L₁₅₁t17 (mm₃ (B₁₂ k) R₁₅₁t17))
eqA₁₅₁t17 : ∀ k i j → sumFin (λ l → (A₁₅₁t17 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t17 k i j)
eqA₁₅₁t17 fzero fzero fzero = refl
eqA₁₅₁t17 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t17 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t17 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t17 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t17 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t17 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t17 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t17 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t17 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t17 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t17 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t17 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t17 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t17 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t17 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t17 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t17 (C₁₅₁t17 k)) R̂₁₅₁t17) i j ≡ (B₁₂ k i j)
eqB₁₅₁t17 fzero fzero fzero = refl
eqB₁₅₁t17 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t17 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t17 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t17 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t17 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t17 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t17 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t17 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t17 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t17 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t17 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t17 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t17 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t17 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t17 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t17 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t17 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t17 {r} ρ = V₁₂-bound r (transport-mat C₁₅₁t17 L̂₁₅₁t17 R̂₁₅₁t17 B₁₂ eqB₁₅₁t17 (to-basis C₁₅₁t17 (leaf-coef B₁₅₁ A₁₅₁t17 C₁₅₁t17 eqA₁₅₁t17 ρ)))

--   型 18: rk = 1, e = 3, Sel = [16]（1 条）; 目标轨道 42（flatten, 界 9）; 证书叶 9 片
A₁₅₁t18 : Fin 3 → Fin 4 → Trit
A₁₅₁t18 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t18 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t18 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₂-bound。
L₁₅₁t18 : Mat₃
L₁₅₁t18 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t18 : Mat₃
R₁₅₁t18 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t18 : Mat₃
L̂₁₅₁t18 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t18 : Mat₃
R̂₁₅₁t18 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t18 : Fin 3 → Mat₃
C₁₅₁t18 k = (mm₃ L₁₅₁t18 (mm₃ (B₄₂ k) R₁₅₁t18))
eqA₁₅₁t18 : ∀ k i j → sumFin (λ l → (A₁₅₁t18 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t18 k i j)
eqA₁₅₁t18 fzero fzero fzero = refl
eqA₁₅₁t18 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t18 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t18 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t18 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t18 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t18 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t18 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t18 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t18 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t18 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t18 (C₁₅₁t18 k)) R̂₁₅₁t18) i j ≡ (B₄₂ k i j)
eqB₁₅₁t18 fzero fzero fzero = refl
eqB₁₅₁t18 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t18 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t18 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t18 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t18 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t18 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t18 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t18 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t18 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t18 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t18 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t18 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t18 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t18 {r} ρ = V₄₂-bound r (transport-mat C₁₅₁t18 L̂₁₅₁t18 R̂₁₅₁t18 B₄₂ eqB₁₅₁t18 (to-basis C₁₅₁t18 (leaf-coef B₁₅₁ A₁₅₁t18 C₁₅₁t18 eqA₁₅₁t18 ρ)))

--   型 19: rk = 1, e = 3, Sel = [17]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 9 片
A₁₅₁t19 : Fin 3 → Fin 4 → Trit
A₁₅₁t19 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t19 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t19 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t19 : Mat₃
L₁₅₁t19 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t19 : Mat₃
R₁₅₁t19 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t19 : Mat₃
L̂₁₅₁t19 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t19 : Mat₃
R̂₁₅₁t19 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t19 : Fin 3 → Mat₃
C₁₅₁t19 k = (mm₃ L₁₅₁t19 (mm₃ (B₅₄ k) R₁₅₁t19))
eqA₁₅₁t19 : ∀ k i j → sumFin (λ l → (A₁₅₁t19 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t19 k i j)
eqA₁₅₁t19 fzero fzero fzero = refl
eqA₁₅₁t19 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t19 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t19 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t19 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t19 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t19 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t19 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t19 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t19 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t19 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t19 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t19 (C₁₅₁t19 k)) R̂₁₅₁t19) i j ≡ (B₅₄ k i j)
eqB₁₅₁t19 fzero fzero fzero = refl
eqB₁₅₁t19 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t19 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t19 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t19 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t19 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t19 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t19 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t19 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t19 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t19 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t19 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t19 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t19 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t19 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t19 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t19 L̂₁₅₁t19 R̂₁₅₁t19 B₅₄ eqB₁₅₁t19 (to-basis C₁₅₁t19 (leaf-coef B₁₅₁ A₁₅₁t19 C₁₅₁t19 eqA₁₅₁t19 ρ)))

--   型 20: rk = 1, e = 3, Sel = [18]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 9 片
A₁₅₁t20 : Fin 3 → Fin 4 → Trit
A₁₅₁t20 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t20 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t20 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t20 : Mat₃
L₁₅₁t20 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t20 : Mat₃
R₁₅₁t20 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t20 : Mat₃
L̂₁₅₁t20 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t20 : Mat₃
R̂₁₅₁t20 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t20 : Fin 3 → Mat₃
C₁₅₁t20 k = (mm₃ L₁₅₁t20 (mm₃ (B₅₄ k) R₁₅₁t20))
eqA₁₅₁t20 : ∀ k i j → sumFin (λ l → (A₁₅₁t20 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t20 k i j)
eqA₁₅₁t20 fzero fzero fzero = refl
eqA₁₅₁t20 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t20 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t20 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t20 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t20 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t20 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t20 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t20 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t20 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t20 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t20 (C₁₅₁t20 k)) R̂₁₅₁t20) i j ≡ (B₅₄ k i j)
eqB₁₅₁t20 fzero fzero fzero = refl
eqB₁₅₁t20 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t20 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t20 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t20 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t20 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t20 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t20 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t20 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t20 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t20 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t20 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t20 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t20 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t20 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t20 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t20 L̂₁₅₁t20 R̂₁₅₁t20 B₅₄ eqB₁₅₁t20 (to-basis C₁₅₁t20 (leaf-coef B₁₅₁ A₁₅₁t20 C₁₅₁t20 eqA₁₅₁t20 ρ)))

--   型 21: rk = 1, e = 3, Sel = [19]（1 条）; 目标轨道 59（degenerate, 界 11）; 证书叶 9 片
A₁₅₁t21 : Fin 3 → Fin 4 → Trit
A₁₅₁t21 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t21 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t21 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₉-bound。
L₁₅₁t21 : Mat₃
L₁₅₁t21 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t21 : Mat₃
R₁₅₁t21 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t21 : Mat₃
L̂₁₅₁t21 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t21 : Mat₃
R̂₁₅₁t21 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t21 : Fin 3 → Mat₃
C₁₅₁t21 k = (mm₃ L₁₅₁t21 (mm₃ (B₅₉ k) R₁₅₁t21))
eqA₁₅₁t21 : ∀ k i j → sumFin (λ l → (A₁₅₁t21 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t21 k i j)
eqA₁₅₁t21 fzero fzero fzero = refl
eqA₁₅₁t21 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t21 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t21 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t21 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t21 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t21 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t21 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t21 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t21 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t21 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t21 (C₁₅₁t21 k)) R̂₁₅₁t21) i j ≡ (B₅₉ k i j)
eqB₁₅₁t21 fzero fzero fzero = refl
eqB₁₅₁t21 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t21 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t21 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t21 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t21 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t21 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t21 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t21 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t21 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t21 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t21 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t21 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t21 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t21 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t21 {r} ρ = V₅₉-bound r (transport-mat C₁₅₁t21 L̂₁₅₁t21 R̂₁₅₁t21 B₅₉ eqB₁₅₁t21 (to-basis C₁₅₁t21 (leaf-coef B₁₅₁ A₁₅₁t21 C₁₅₁t21 eqA₁₅₁t21 ρ)))

--   型 22: rk = 1, e = 3, Sel = [20]（1 条）; 目标轨道 61（degenerate, 界 11）; 证书叶 9 片
A₁₅₁t22 : Fin 3 → Fin 4 → Trit
A₁₅₁t22 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t22 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t22 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₁-bound。
L₁₅₁t22 : Mat₃
L₁₅₁t22 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t22 : Mat₃
R₁₅₁t22 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t22 : Mat₃
L̂₁₅₁t22 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t22 : Mat₃
R̂₁₅₁t22 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t22 : Fin 3 → Mat₃
C₁₅₁t22 k = (mm₃ L₁₅₁t22 (mm₃ (B₆₁ k) R₁₅₁t22))
eqA₁₅₁t22 : ∀ k i j → sumFin (λ l → (A₁₅₁t22 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t22 k i j)
eqA₁₅₁t22 fzero fzero fzero = refl
eqA₁₅₁t22 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t22 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t22 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t22 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t22 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t22 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t22 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t22 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t22 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t22 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t22 (C₁₅₁t22 k)) R̂₁₅₁t22) i j ≡ (B₆₁ k i j)
eqB₁₅₁t22 fzero fzero fzero = refl
eqB₁₅₁t22 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t22 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t22 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t22 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t22 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t22 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t22 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t22 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t22 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t22 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t22 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t22 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t22 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t22 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t22 {r} ρ = V₆₁-bound r (transport-mat C₁₅₁t22 L̂₁₅₁t22 R̂₁₅₁t22 B₆₁ eqB₁₅₁t22 (to-basis C₁₅₁t22 (leaf-coef B₁₅₁ A₁₅₁t22 C₁₅₁t22 eqA₁₅₁t22 ρ)))

--   型 23: rk = 1, e = 3, Sel = [21]（1 条）; 目标轨道 61（degenerate, 界 11）; 证书叶 9 片
A₁₅₁t23 : Fin 3 → Fin 4 → Trit
A₁₅₁t23 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t23 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t23 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₁-bound。
L₁₅₁t23 : Mat₃
L₁₅₁t23 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t23 : Mat₃
R₁₅₁t23 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t23 : Mat₃
L̂₁₅₁t23 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t23 : Mat₃
R̂₁₅₁t23 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t23 : Fin 3 → Mat₃
C₁₅₁t23 k = (mm₃ L₁₅₁t23 (mm₃ (B₆₁ k) R₁₅₁t23))
eqA₁₅₁t23 : ∀ k i j → sumFin (λ l → (A₁₅₁t23 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t23 k i j)
eqA₁₅₁t23 fzero fzero fzero = refl
eqA₁₅₁t23 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t23 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t23 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t23 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t23 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t23 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t23 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t23 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t23 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t23 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t23 (C₁₅₁t23 k)) R̂₁₅₁t23) i j ≡ (B₆₁ k i j)
eqB₁₅₁t23 fzero fzero fzero = refl
eqB₁₅₁t23 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t23 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t23 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t23 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t23 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t23 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t23 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t23 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t23 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t23 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t23 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t23 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t23 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t23 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t23 {r} ρ = V₆₁-bound r (transport-mat C₁₅₁t23 L̂₁₅₁t23 R̂₁₅₁t23 B₆₁ eqB₁₅₁t23 (to-basis C₁₅₁t23 (leaf-coef B₁₅₁ A₁₅₁t23 C₁₅₁t23 eqA₁₅₁t23 ρ)))

--   型 24: rk = 2, e = 2, Sel = [7, 19, 22, 34]（4 条）; 目标轨道 12（flatten, 界 9）; 证书叶 35 片
A₁₅₁t24 : Fin 2 → Fin 4 → Trit
A₁₅₁t24 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t24 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₂-bound。
L₁₅₁t24 : Mat₃
L₁₅₁t24 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₁₅₁t24 : Mat₃
R₁₅₁t24 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t24 : Mat₃
L̂₁₅₁t24 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t24 : Mat₃
R̂₁₅₁t24 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t24 : Fin 2 → Mat₃
C₁₅₁t24 k = (mm₃ L₁₅₁t24 (mm₃ (B₁₂ k) R₁₅₁t24))
eqA₁₅₁t24 : ∀ k i j → sumFin (λ l → (A₁₅₁t24 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t24 k i j)
eqA₁₅₁t24 fzero fzero fzero = refl
eqA₁₅₁t24 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t24 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t24 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t24 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t24 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t24 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t24 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t24 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t24 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t24 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t24 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t24 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t24 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t24 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t24 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t24 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t24 (C₁₅₁t24 k)) R̂₁₅₁t24) i j ≡ (B₁₂ k i j)
eqB₁₅₁t24 fzero fzero fzero = refl
eqB₁₅₁t24 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t24 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t24 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t24 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t24 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t24 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t24 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t24 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t24 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t24 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t24 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t24 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t24 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t24 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t24 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t24 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t24 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t24 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t24 {r} ρ = V₁₂-bound r (transport-mat C₁₅₁t24 L̂₁₅₁t24 R̂₁₅₁t24 B₁₂ eqB₁₅₁t24 (to-basis C₁₅₁t24 (leaf-coef B₁₅₁ A₁₅₁t24 C₁₅₁t24 eqA₁₅₁t24 ρ)))

--   型 25: rk = 2, e = 2, Sel = [10, 16, 22, 37]（4 条）; 目标轨道 6（flatten, 界 6）; 证书叶 1 片
A₁₅₁t25 : Fin 2 → Fin 4 → Trit
A₁₅₁t25 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t25 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆-bound。
L₁₅₁t25 : Mat₃
L₁₅₁t25 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t25 : Mat₃
R₁₅₁t25 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t25 : Mat₃
L̂₁₅₁t25 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t25 : Mat₃
R̂₁₅₁t25 i j = (((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₁₅₁t25 : Fin 2 → Mat₃
C₁₅₁t25 k = (mm₃ L₁₅₁t25 (mm₃ (B₆ k) R₁₅₁t25))
eqA₁₅₁t25 : ∀ k i j → sumFin (λ l → (A₁₅₁t25 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t25 k i j)
eqA₁₅₁t25 fzero fzero fzero = refl
eqA₁₅₁t25 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t25 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t25 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t25 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t25 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t25 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t25 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t25 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t25 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t25 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t25 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t25 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t25 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t25 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t25 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t25 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t25 (C₁₅₁t25 k)) R̂₁₅₁t25) i j ≡ (B₆ k i j)
eqB₁₅₁t25 fzero fzero fzero = refl
eqB₁₅₁t25 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t25 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t25 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t25 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t25 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t25 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t25 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t25 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t25 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t25 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t25 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t25 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t25 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t25 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t25 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t25 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t25 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t25 c k) ⊗ (T₁₅₁ k y z))) r → 6 ≤ r
hyp₁₅₁t25 {r} ρ = V₆-bound r (transport-mat C₁₅₁t25 L̂₁₅₁t25 R̂₁₅₁t25 B₆ eqB₁₅₁t25 (to-basis C₁₅₁t25 (leaf-coef B₁₅₁ A₁₅₁t25 C₁₅₁t25 eqA₁₅₁t25 ρ)))

--   型 26: rk = 1, e = 3, Sel = [22]（1 条）; 目标轨道 42（flatten, 界 9）; 证书叶 3 片
A₁₅₁t26 : Fin 3 → Fin 4 → Trit
A₁₅₁t26 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t26 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t26 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₂-bound。
L₁₅₁t26 : Mat₃
L₁₅₁t26 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₁₅₁t26 : Mat₃
R₁₅₁t26 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t26 : Mat₃
L̂₁₅₁t26 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t26 : Mat₃
R̂₁₅₁t26 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t26 : Fin 3 → Mat₃
C₁₅₁t26 k = (mm₃ L₁₅₁t26 (mm₃ (B₄₂ k) R₁₅₁t26))
eqA₁₅₁t26 : ∀ k i j → sumFin (λ l → (A₁₅₁t26 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t26 k i j)
eqA₁₅₁t26 fzero fzero fzero = refl
eqA₁₅₁t26 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t26 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t26 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t26 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t26 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t26 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t26 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t26 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t26 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t26 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t26 (C₁₅₁t26 k)) R̂₁₅₁t26) i j ≡ (B₄₂ k i j)
eqB₁₅₁t26 fzero fzero fzero = refl
eqB₁₅₁t26 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t26 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t26 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t26 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t26 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t26 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t26 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t26 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t26 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t26 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t26 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t26 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t26 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t26 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t26 {r} ρ = V₄₂-bound r (transport-mat C₁₅₁t26 L̂₁₅₁t26 R̂₁₅₁t26 B₄₂ eqB₁₅₁t26 (to-basis C₁₅₁t26 (leaf-coef B₁₅₁ A₁₅₁t26 C₁₅₁t26 eqA₁₅₁t26 ρ)))

--   型 27: rk = 1, e = 3, Sel = [23]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 3 片
A₁₅₁t27 : Fin 3 → Fin 4 → Trit
A₁₅₁t27 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t27 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t27 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t27 : Mat₃
L₁₅₁t27 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t27 : Mat₃
R₁₅₁t27 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t27 : Mat₃
L̂₁₅₁t27 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t27 : Mat₃
R̂₁₅₁t27 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t27 : Fin 3 → Mat₃
C₁₅₁t27 k = (mm₃ L₁₅₁t27 (mm₃ (B₅₄ k) R₁₅₁t27))
eqA₁₅₁t27 : ∀ k i j → sumFin (λ l → (A₁₅₁t27 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t27 k i j)
eqA₁₅₁t27 fzero fzero fzero = refl
eqA₁₅₁t27 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t27 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t27 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t27 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t27 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t27 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t27 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t27 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t27 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t27 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t27 (C₁₅₁t27 k)) R̂₁₅₁t27) i j ≡ (B₅₄ k i j)
eqB₁₅₁t27 fzero fzero fzero = refl
eqB₁₅₁t27 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t27 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t27 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t27 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t27 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t27 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t27 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t27 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t27 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t27 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t27 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t27 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t27 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t27 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t27 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t27 L̂₁₅₁t27 R̂₁₅₁t27 B₅₄ eqB₁₅₁t27 (to-basis C₁₅₁t27 (leaf-coef B₁₅₁ A₁₅₁t27 C₁₅₁t27 eqA₁₅₁t27 ρ)))

--   型 28: rk = 1, e = 3, Sel = [24]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 3 片
A₁₅₁t28 : Fin 3 → Fin 4 → Trit
A₁₅₁t28 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t28 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t28 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t28 : Mat₃
L₁₅₁t28 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t28 : Mat₃
R₁₅₁t28 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t28 : Mat₃
L̂₁₅₁t28 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t28 : Mat₃
R̂₁₅₁t28 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t28 : Fin 3 → Mat₃
C₁₅₁t28 k = (mm₃ L₁₅₁t28 (mm₃ (B₅₄ k) R₁₅₁t28))
eqA₁₅₁t28 : ∀ k i j → sumFin (λ l → (A₁₅₁t28 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t28 k i j)
eqA₁₅₁t28 fzero fzero fzero = refl
eqA₁₅₁t28 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t28 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t28 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t28 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t28 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t28 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t28 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t28 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t28 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t28 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t28 (C₁₅₁t28 k)) R̂₁₅₁t28) i j ≡ (B₅₄ k i j)
eqB₁₅₁t28 fzero fzero fzero = refl
eqB₁₅₁t28 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t28 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t28 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t28 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t28 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t28 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t28 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t28 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t28 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t28 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t28 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t28 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t28 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t28 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t28 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t28 L̂₁₅₁t28 R̂₁₅₁t28 B₅₄ eqB₁₅₁t28 (to-basis C₁₅₁t28 (leaf-coef B₁₅₁ A₁₅₁t28 C₁₅₁t28 eqA₁₅₁t28 ρ)))

--   型 29: rk = 1, e = 3, Sel = [25]（1 条）; 目标轨道 59（degenerate, 界 11）; 证书叶 3 片
A₁₅₁t29 : Fin 3 → Fin 4 → Trit
A₁₅₁t29 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t29 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t29 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₉-bound。
L₁₅₁t29 : Mat₃
L₁₅₁t29 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t29 : Mat₃
R₁₅₁t29 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t29 : Mat₃
L̂₁₅₁t29 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t29 : Mat₃
R̂₁₅₁t29 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t29 : Fin 3 → Mat₃
C₁₅₁t29 k = (mm₃ L₁₅₁t29 (mm₃ (B₅₉ k) R₁₅₁t29))
eqA₁₅₁t29 : ∀ k i j → sumFin (λ l → (A₁₅₁t29 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t29 k i j)
eqA₁₅₁t29 fzero fzero fzero = refl
eqA₁₅₁t29 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t29 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t29 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t29 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t29 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t29 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t29 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t29 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t29 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t29 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t29 (C₁₅₁t29 k)) R̂₁₅₁t29) i j ≡ (B₅₉ k i j)
eqB₁₅₁t29 fzero fzero fzero = refl
eqB₁₅₁t29 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t29 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t29 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t29 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t29 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t29 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t29 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t29 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t29 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t29 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t29 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t29 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t29 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t29 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t29 {r} ρ = V₅₉-bound r (transport-mat C₁₅₁t29 L̂₁₅₁t29 R̂₁₅₁t29 B₅₉ eqB₁₅₁t29 (to-basis C₁₅₁t29 (leaf-coef B₁₅₁ A₁₅₁t29 C₁₅₁t29 eqA₁₅₁t29 ρ)))

--   型 30: rk = 1, e = 3, Sel = [26]（1 条）; 目标轨道 61（degenerate, 界 11）; 证书叶 3 片
A₁₅₁t30 : Fin 3 → Fin 4 → Trit
A₁₅₁t30 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t30 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t30 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₁-bound。
L₁₅₁t30 : Mat₃
L₁₅₁t30 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t30 : Mat₃
R₁₅₁t30 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t30 : Mat₃
L̂₁₅₁t30 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t30 : Mat₃
R̂₁₅₁t30 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t30 : Fin 3 → Mat₃
C₁₅₁t30 k = (mm₃ L₁₅₁t30 (mm₃ (B₆₁ k) R₁₅₁t30))
eqA₁₅₁t30 : ∀ k i j → sumFin (λ l → (A₁₅₁t30 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t30 k i j)
eqA₁₅₁t30 fzero fzero fzero = refl
eqA₁₅₁t30 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t30 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t30 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t30 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t30 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t30 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t30 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t30 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t30 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t30 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t30 (C₁₅₁t30 k)) R̂₁₅₁t30) i j ≡ (B₆₁ k i j)
eqB₁₅₁t30 fzero fzero fzero = refl
eqB₁₅₁t30 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t30 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t30 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t30 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t30 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t30 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t30 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t30 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t30 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t30 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t30 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t30 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t30 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t30 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t30 {r} ρ = V₆₁-bound r (transport-mat C₁₅₁t30 L̂₁₅₁t30 R̂₁₅₁t30 B₆₁ eqB₁₅₁t30 (to-basis C₁₅₁t30 (leaf-coef B₁₅₁ A₁₅₁t30 C₁₅₁t30 eqA₁₅₁t30 ρ)))

--   型 31: rk = 1, e = 3, Sel = [27]（1 条）; 目标轨道 61（degenerate, 界 11）; 证书叶 3 片
A₁₅₁t31 : Fin 3 → Fin 4 → Trit
A₁₅₁t31 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t31 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t31 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₁-bound。
L₁₅₁t31 : Mat₃
L₁₅₁t31 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t31 : Mat₃
R₁₅₁t31 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t31 : Mat₃
L̂₁₅₁t31 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t31 : Mat₃
R̂₁₅₁t31 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t31 : Fin 3 → Mat₃
C₁₅₁t31 k = (mm₃ L₁₅₁t31 (mm₃ (B₆₁ k) R₁₅₁t31))
eqA₁₅₁t31 : ∀ k i j → sumFin (λ l → (A₁₅₁t31 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t31 k i j)
eqA₁₅₁t31 fzero fzero fzero = refl
eqA₁₅₁t31 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t31 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t31 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t31 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t31 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t31 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t31 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t31 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t31 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t31 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t31 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t31 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t31 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t31 (C₁₅₁t31 k)) R̂₁₅₁t31) i j ≡ (B₆₁ k i j)
eqB₁₅₁t31 fzero fzero fzero = refl
eqB₁₅₁t31 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t31 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t31 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t31 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t31 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t31 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t31 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t31 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t31 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t31 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t31 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t31 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t31 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t31 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t31 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t31 {r} ρ = V₆₁-bound r (transport-mat C₁₅₁t31 L̂₁₅₁t31 R̂₁₅₁t31 B₆₁ eqB₁₅₁t31 (to-basis C₁₅₁t31 (leaf-coef B₁₅₁ A₁₅₁t31 C₁₅₁t31 eqA₁₅₁t31 ρ)))

--   型 32: rk = 1, e = 3, Sel = [28]（1 条）; 目标轨道 37（backtracking, 界 11）; 证书叶 3 片
A₁₅₁t32 : Fin 3 → Fin 4 → Trit
A₁₅₁t32 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t32 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t32 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₃₇-bound。
L₁₅₁t32 : Mat₃
L₁₅₁t32 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t32 : Mat₃
R₁₅₁t32 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t32 : Mat₃
L̂₁₅₁t32 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t32 : Mat₃
R̂₁₅₁t32 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t32 : Fin 3 → Mat₃
C₁₅₁t32 k = (mm₃ L₁₅₁t32 (mm₃ (B₃₇ k) R₁₅₁t32))
eqA₁₅₁t32 : ∀ k i j → sumFin (λ l → (A₁₅₁t32 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t32 k i j)
eqA₁₅₁t32 fzero fzero fzero = refl
eqA₁₅₁t32 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t32 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t32 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t32 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t32 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t32 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t32 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t32 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t32 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t32 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t32 (C₁₅₁t32 k)) R̂₁₅₁t32) i j ≡ (B₃₇ k i j)
eqB₁₅₁t32 fzero fzero fzero = refl
eqB₁₅₁t32 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t32 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t32 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t32 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t32 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t32 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t32 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t32 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t32 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t32 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t32 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t32 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t32 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t32 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t32 {r} ρ = V₃₇-bound r (transport-mat C₁₅₁t32 L̂₁₅₁t32 R̂₁₅₁t32 B₃₇ eqB₁₅₁t32 (to-basis C₁₅₁t32 (leaf-coef B₁₅₁ A₁₅₁t32 C₁₅₁t32 eqA₁₅₁t32 ρ)))

--   型 33: rk = 1, e = 3, Sel = [29]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 3 片
A₁₅₁t33 : Fin 3 → Fin 4 → Trit
A₁₅₁t33 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t33 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t33 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t33 : Mat₃
L₁₅₁t33 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t33 : Mat₃
R₁₅₁t33 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t33 : Mat₃
L̂₁₅₁t33 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t33 : Mat₃
R̂₁₅₁t33 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t33 : Fin 3 → Mat₃
C₁₅₁t33 k = (mm₃ L₁₅₁t33 (mm₃ (B₅₂ k) R₁₅₁t33))
eqA₁₅₁t33 : ∀ k i j → sumFin (λ l → (A₁₅₁t33 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t33 k i j)
eqA₁₅₁t33 fzero fzero fzero = refl
eqA₁₅₁t33 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t33 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t33 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t33 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t33 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t33 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t33 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t33 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t33 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t33 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t33 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t33 (C₁₅₁t33 k)) R̂₁₅₁t33) i j ≡ (B₅₂ k i j)
eqB₁₅₁t33 fzero fzero fzero = refl
eqB₁₅₁t33 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t33 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t33 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t33 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t33 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t33 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t33 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t33 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t33 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t33 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t33 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t33 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t33 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t33 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t33 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t33 L̂₁₅₁t33 R̂₁₅₁t33 B₅₂ eqB₁₅₁t33 (to-basis C₁₅₁t33 (leaf-coef B₁₅₁ A₁₅₁t33 C₁₅₁t33 eqA₁₅₁t33 ρ)))

--   型 34: rk = 1, e = 3, Sel = [30]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 3 片
A₁₅₁t34 : Fin 3 → Fin 4 → Trit
A₁₅₁t34 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t34 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t34 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t34 : Mat₃
L₁₅₁t34 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t34 : Mat₃
R₁₅₁t34 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t34 : Mat₃
L̂₁₅₁t34 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t34 : Mat₃
R̂₁₅₁t34 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t34 : Fin 3 → Mat₃
C₁₅₁t34 k = (mm₃ L₁₅₁t34 (mm₃ (B₅₂ k) R₁₅₁t34))
eqA₁₅₁t34 : ∀ k i j → sumFin (λ l → (A₁₅₁t34 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t34 k i j)
eqA₁₅₁t34 fzero fzero fzero = refl
eqA₁₅₁t34 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t34 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t34 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t34 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t34 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t34 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t34 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t34 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t34 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t34 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t34 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t34 (C₁₅₁t34 k)) R̂₁₅₁t34) i j ≡ (B₅₂ k i j)
eqB₁₅₁t34 fzero fzero fzero = refl
eqB₁₅₁t34 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t34 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t34 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t34 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t34 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t34 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t34 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t34 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t34 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t34 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t34 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t34 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t34 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t34 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t34 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t34 L̂₁₅₁t34 R̂₁₅₁t34 B₅₂ eqB₁₅₁t34 (to-basis C₁₅₁t34 (leaf-coef B₁₅₁ A₁₅₁t34 C₁₅₁t34 eqA₁₅₁t34 ρ)))

--   型 35: rk = 2, e = 2, Sel = [10, 19, 25, 31]（4 条）; 目标轨道 12（flatten, 界 9）; 证书叶 18 片
A₁₅₁t35 : Fin 2 → Fin 4 → Trit
A₁₅₁t35 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t35 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₂-bound。
L₁₅₁t35 : Mat₃
L₁₅₁t35 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₁₅₁t35 : Mat₃
R₁₅₁t35 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t35 : Mat₃
L̂₁₅₁t35 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t35 : Mat₃
R̂₁₅₁t35 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t35 : Fin 2 → Mat₃
C₁₅₁t35 k = (mm₃ L₁₅₁t35 (mm₃ (B₁₂ k) R₁₅₁t35))
eqA₁₅₁t35 : ∀ k i j → sumFin (λ l → (A₁₅₁t35 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t35 k i j)
eqA₁₅₁t35 fzero fzero fzero = refl
eqA₁₅₁t35 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t35 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t35 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t35 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t35 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t35 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t35 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t35 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t35 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t35 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t35 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t35 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t35 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t35 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t35 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t35 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t35 (C₁₅₁t35 k)) R̂₁₅₁t35) i j ≡ (B₁₂ k i j)
eqB₁₅₁t35 fzero fzero fzero = refl
eqB₁₅₁t35 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t35 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t35 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t35 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t35 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t35 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t35 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t35 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t35 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t35 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t35 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t35 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t35 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t35 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t35 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t35 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t35 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t35 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t35 {r} ρ = V₁₂-bound r (transport-mat C₁₅₁t35 L̂₁₅₁t35 R̂₁₅₁t35 B₁₂ eqB₁₅₁t35 (to-basis C₁₅₁t35 (leaf-coef B₁₅₁ A₁₅₁t35 C₁₅₁t35 eqA₁₅₁t35 ρ)))

--   型 36: rk = 2, e = 2, Sel = [7, 16, 28, 31]（4 条）; 目标轨道 6（flatten, 界 6）; 证书叶 1 片
A₁₅₁t36 : Fin 2 → Fin 4 → Trit
A₁₅₁t36 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t36 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆-bound。
L₁₅₁t36 : Mat₃
L₁₅₁t36 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t36 : Mat₃
R₁₅₁t36 i j = ((((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t36 : Mat₃
L̂₁₅₁t36 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t36 : Mat₃
R̂₁₅₁t36 i j = (((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₁₅₁t36 : Fin 2 → Mat₃
C₁₅₁t36 k = (mm₃ L₁₅₁t36 (mm₃ (B₆ k) R₁₅₁t36))
eqA₁₅₁t36 : ∀ k i j → sumFin (λ l → (A₁₅₁t36 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t36 k i j)
eqA₁₅₁t36 fzero fzero fzero = refl
eqA₁₅₁t36 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t36 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t36 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t36 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t36 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t36 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t36 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t36 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t36 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t36 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t36 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t36 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t36 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t36 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t36 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t36 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t36 (C₁₅₁t36 k)) R̂₁₅₁t36) i j ≡ (B₆ k i j)
eqB₁₅₁t36 fzero fzero fzero = refl
eqB₁₅₁t36 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t36 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t36 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t36 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t36 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t36 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t36 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t36 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t36 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t36 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t36 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t36 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t36 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t36 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t36 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t36 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t36 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t36 c k) ⊗ (T₁₅₁ k y z))) r → 6 ≤ r
hyp₁₅₁t36 {r} ρ = V₆-bound r (transport-mat C₁₅₁t36 L̂₁₅₁t36 R̂₁₅₁t36 B₆ eqB₁₅₁t36 (to-basis C₁₅₁t36 (leaf-coef B₁₅₁ A₁₅₁t36 C₁₅₁t36 eqA₁₅₁t36 ρ)))

--   型 37: rk = 2, e = 2, Sel = [4, 13, 22, 31]（4 条）; 目标轨道 6（flatten, 界 6）; 证书叶 1 片
A₁₅₁t37 : Fin 2 → Fin 4 → Trit
A₁₅₁t37 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t37 (fsuc fzero) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆-bound。
L₁₅₁t37 : Mat₃
L₁₅₁t37 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₁₅₁t37 : Mat₃
R₁₅₁t37 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
L̂₁₅₁t37 : Mat₃
L̂₁₅₁t37 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t37 : Mat₃
R̂₁₅₁t37 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₁₅₁t37 : Fin 2 → Mat₃
C₁₅₁t37 k = (mm₃ L₁₅₁t37 (mm₃ (B₆ k) R₁₅₁t37))
eqA₁₅₁t37 : ∀ k i j → sumFin (λ l → (A₁₅₁t37 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t37 k i j)
eqA₁₅₁t37 fzero fzero fzero = refl
eqA₁₅₁t37 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t37 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t37 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t37 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t37 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t37 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t37 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t37 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t37 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t37 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t37 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t37 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t37 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t37 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t37 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t37 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t37 (C₁₅₁t37 k)) R̂₁₅₁t37) i j ≡ (B₆ k i j)
eqB₁₅₁t37 fzero fzero fzero = refl
eqB₁₅₁t37 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t37 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t37 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t37 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t37 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t37 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t37 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t37 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t37 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t37 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t37 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t37 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t37 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t37 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t37 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t37 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t37 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t37 c k) ⊗ (T₁₅₁ k y z))) r → 6 ≤ r
hyp₁₅₁t37 {r} ρ = V₆-bound r (transport-mat C₁₅₁t37 L̂₁₅₁t37 R̂₁₅₁t37 B₆ eqB₁₅₁t37 (to-basis C₁₅₁t37 (leaf-coef B₁₅₁ A₁₅₁t37 C₁₅₁t37 eqA₁₅₁t37 ρ)))

--   型 38: rk = 1, e = 3, Sel = [31]（1 条）; 目标轨道 42（flatten, 界 9）; 证书叶 1 片
A₁₅₁t38 : Fin 3 → Fin 4 → Trit
A₁₅₁t38 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t38 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t38 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₄₂-bound。
L₁₅₁t38 : Mat₃
L₁₅₁t38 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R₁₅₁t38 : Mat₃
R₁₅₁t38 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t38 : Mat₃
L̂₁₅₁t38 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t38 : Mat₃
R̂₁₅₁t38 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t38 : Fin 3 → Mat₃
C₁₅₁t38 k = (mm₃ L₁₅₁t38 (mm₃ (B₄₂ k) R₁₅₁t38))
eqA₁₅₁t38 : ∀ k i j → sumFin (λ l → (A₁₅₁t38 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t38 k i j)
eqA₁₅₁t38 fzero fzero fzero = refl
eqA₁₅₁t38 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t38 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t38 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t38 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t38 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t38 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t38 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t38 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t38 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t38 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t38 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t38 (C₁₅₁t38 k)) R̂₁₅₁t38) i j ≡ (B₄₂ k i j)
eqB₁₅₁t38 fzero fzero fzero = refl
eqB₁₅₁t38 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t38 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t38 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t38 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t38 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t38 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t38 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t38 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t38 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t38 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t38 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t38 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t38 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t38 c k) ⊗ (T₁₅₁ k y z))) r → 9 ≤ r
hyp₁₅₁t38 {r} ρ = V₄₂-bound r (transport-mat C₁₅₁t38 L̂₁₅₁t38 R̂₁₅₁t38 B₄₂ eqB₁₅₁t38 (to-basis C₁₅₁t38 (leaf-coef B₁₅₁ A₁₅₁t38 C₁₅₁t38 eqA₁₅₁t38 ρ)))

--   型 39: rk = 1, e = 3, Sel = [32]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 1 片
A₁₅₁t39 : Fin 3 → Fin 4 → Trit
A₁₅₁t39 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t39 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t39 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t39 : Mat₃
L₁₅₁t39 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t39 : Mat₃
R₁₅₁t39 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t39 : Mat₃
L̂₁₅₁t39 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t39 : Mat₃
R̂₁₅₁t39 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t39 : Fin 3 → Mat₃
C₁₅₁t39 k = (mm₃ L₁₅₁t39 (mm₃ (B₅₄ k) R₁₅₁t39))
eqA₁₅₁t39 : ∀ k i j → sumFin (λ l → (A₁₅₁t39 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t39 k i j)
eqA₁₅₁t39 fzero fzero fzero = refl
eqA₁₅₁t39 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t39 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t39 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t39 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t39 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t39 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t39 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t39 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t39 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t39 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t39 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t39 (C₁₅₁t39 k)) R̂₁₅₁t39) i j ≡ (B₅₄ k i j)
eqB₁₅₁t39 fzero fzero fzero = refl
eqB₁₅₁t39 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t39 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t39 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t39 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t39 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t39 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t39 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t39 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t39 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t39 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t39 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t39 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t39 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t39 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t39 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t39 L̂₁₅₁t39 R̂₁₅₁t39 B₅₄ eqB₁₅₁t39 (to-basis C₁₅₁t39 (leaf-coef B₁₅₁ A₁₅₁t39 C₁₅₁t39 eqA₁₅₁t39 ρ)))

--   型 40: rk = 1, e = 3, Sel = [33]（1 条）; 目标轨道 54（degenerate, 界 11）; 证书叶 1 片
A₁₅₁t40 : Fin 3 → Fin 4 → Trit
A₁₅₁t40 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t40 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t40 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₄-bound。
L₁₅₁t40 : Mat₃
L₁₅₁t40 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t40 : Mat₃
R₁₅₁t40 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t40 : Mat₃
L̂₁₅₁t40 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t40 : Mat₃
R̂₁₅₁t40 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t40 : Fin 3 → Mat₃
C₁₅₁t40 k = (mm₃ L₁₅₁t40 (mm₃ (B₅₄ k) R₁₅₁t40))
eqA₁₅₁t40 : ∀ k i j → sumFin (λ l → (A₁₅₁t40 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t40 k i j)
eqA₁₅₁t40 fzero fzero fzero = refl
eqA₁₅₁t40 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t40 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t40 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t40 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t40 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t40 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t40 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t40 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t40 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t40 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t40 (C₁₅₁t40 k)) R̂₁₅₁t40) i j ≡ (B₅₄ k i j)
eqB₁₅₁t40 fzero fzero fzero = refl
eqB₁₅₁t40 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t40 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t40 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t40 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t40 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t40 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t40 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t40 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t40 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t40 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t40 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t40 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t40 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t40 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t40 {r} ρ = V₅₄-bound r (transport-mat C₁₅₁t40 L̂₁₅₁t40 R̂₁₅₁t40 B₅₄ eqB₁₅₁t40 (to-basis C₁₅₁t40 (leaf-coef B₁₅₁ A₁₅₁t40 C₁₅₁t40 eqA₁₅₁t40 ρ)))

--   型 41: rk = 1, e = 3, Sel = [34]（1 条）; 目标轨道 59（degenerate, 界 11）; 证书叶 1 片
A₁₅₁t41 : Fin 3 → Fin 4 → Trit
A₁₅₁t41 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t41 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t41 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₉-bound。
L₁₅₁t41 : Mat₃
L₁₅₁t41 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t41 : Mat₃
R₁₅₁t41 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t41 : Mat₃
L̂₁₅₁t41 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t41 : Mat₃
R̂₁₅₁t41 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t41 : Fin 3 → Mat₃
C₁₅₁t41 k = (mm₃ L₁₅₁t41 (mm₃ (B₅₉ k) R₁₅₁t41))
eqA₁₅₁t41 : ∀ k i j → sumFin (λ l → (A₁₅₁t41 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t41 k i j)
eqA₁₅₁t41 fzero fzero fzero = refl
eqA₁₅₁t41 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t41 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t41 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t41 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t41 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t41 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t41 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t41 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t41 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t41 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t41 (C₁₅₁t41 k)) R̂₁₅₁t41) i j ≡ (B₅₉ k i j)
eqB₁₅₁t41 fzero fzero fzero = refl
eqB₁₅₁t41 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t41 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t41 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t41 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t41 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t41 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t41 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t41 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t41 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t41 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t41 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t41 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t41 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t41 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t41 {r} ρ = V₅₉-bound r (transport-mat C₁₅₁t41 L̂₁₅₁t41 R̂₁₅₁t41 B₅₉ eqB₁₅₁t41 (to-basis C₁₅₁t41 (leaf-coef B₁₅₁ A₁₅₁t41 C₁₅₁t41 eqA₁₅₁t41 ρ)))

--   型 42: rk = 1, e = 3, Sel = [35]（1 条）; 目标轨道 61（degenerate, 界 11）; 证书叶 1 片
A₁₅₁t42 : Fin 3 → Fin 4 → Trit
A₁₅₁t42 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
A₁₅₁t42 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t42 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₁-bound。
L₁₅₁t42 : Mat₃
L₁₅₁t42 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t42 : Mat₃
R₁₅₁t42 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t42 : Mat₃
L̂₁₅₁t42 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t42 : Mat₃
R̂₁₅₁t42 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t42 : Fin 3 → Mat₃
C₁₅₁t42 k = (mm₃ L₁₅₁t42 (mm₃ (B₆₁ k) R₁₅₁t42))
eqA₁₅₁t42 : ∀ k i j → sumFin (λ l → (A₁₅₁t42 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t42 k i j)
eqA₁₅₁t42 fzero fzero fzero = refl
eqA₁₅₁t42 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t42 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t42 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t42 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t42 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t42 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t42 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t42 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t42 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t42 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t42 (C₁₅₁t42 k)) R̂₁₅₁t42) i j ≡ (B₆₁ k i j)
eqB₁₅₁t42 fzero fzero fzero = refl
eqB₁₅₁t42 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t42 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t42 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t42 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t42 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t42 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t42 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t42 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t42 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t42 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t42 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t42 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t42 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t42 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t42 {r} ρ = V₆₁-bound r (transport-mat C₁₅₁t42 L̂₁₅₁t42 R̂₁₅₁t42 B₆₁ eqB₁₅₁t42 (to-basis C₁₅₁t42 (leaf-coef B₁₅₁ A₁₅₁t42 C₁₅₁t42 eqA₁₅₁t42 ρ)))

--   型 43: rk = 1, e = 3, Sel = [36]（1 条）; 目标轨道 61（degenerate, 界 11）; 证书叶 1 片
A₁₅₁t43 : Fin 3 → Fin 4 → Trit
A₁₅₁t43 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t43 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t43 (fsuc (fsuc fzero)) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₆₁-bound。
L₁₅₁t43 : Mat₃
L₁₅₁t43 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t43 : Mat₃
R₁₅₁t43 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t43 : Mat₃
L̂₁₅₁t43 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t43 : Mat₃
R̂₁₅₁t43 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t43 : Fin 3 → Mat₃
C₁₅₁t43 k = (mm₃ L₁₅₁t43 (mm₃ (B₆₁ k) R₁₅₁t43))
eqA₁₅₁t43 : ∀ k i j → sumFin (λ l → (A₁₅₁t43 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t43 k i j)
eqA₁₅₁t43 fzero fzero fzero = refl
eqA₁₅₁t43 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t43 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t43 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t43 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t43 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t43 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t43 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t43 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t43 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t43 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t43 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t43 (C₁₅₁t43 k)) R̂₁₅₁t43) i j ≡ (B₆₁ k i j)
eqB₁₅₁t43 fzero fzero fzero = refl
eqB₁₅₁t43 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t43 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t43 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t43 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t43 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t43 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t43 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t43 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t43 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t43 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t43 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t43 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t43 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t43 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t43 {r} ρ = V₆₁-bound r (transport-mat C₁₅₁t43 L̂₁₅₁t43 R̂₁₅₁t43 B₆₁ eqB₁₅₁t43 (to-basis C₁₅₁t43 (leaf-coef B₁₅₁ A₁₅₁t43 C₁₅₁t43 eqA₁₅₁t43 ρ)))

--   型 44: rk = 1, e = 3, Sel = [37]（1 条）; 目标轨道 37（backtracking, 界 11）; 证书叶 1 片
A₁₅₁t44 : Fin 3 → Fin 4 → Trit
A₁₅₁t44 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t44 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
A₁₅₁t44 (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₃₇-bound。
L₁₅₁t44 : Mat₃
L₁₅₁t44 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
R₁₅₁t44 : Mat₃
R₁₅₁t44 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₁₅₁t44 : Mat₃
L̂₁₅₁t44 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
R̂₁₅₁t44 : Mat₃
R̂₁₅₁t44 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
C₁₅₁t44 : Fin 3 → Mat₃
C₁₅₁t44 k = (mm₃ L₁₅₁t44 (mm₃ (B₃₇ k) R₁₅₁t44))
eqA₁₅₁t44 : ∀ k i j → sumFin (λ l → (A₁₅₁t44 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t44 k i j)
eqA₁₅₁t44 fzero fzero fzero = refl
eqA₁₅₁t44 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t44 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t44 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t44 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t44 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t44 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t44 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t44 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t44 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t44 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t44 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t44 (C₁₅₁t44 k)) R̂₁₅₁t44) i j ≡ (B₃₇ k i j)
eqB₁₅₁t44 fzero fzero fzero = refl
eqB₁₅₁t44 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t44 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t44 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t44 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t44 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t44 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t44 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t44 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t44 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t44 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t44 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t44 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t44 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t44 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t44 {r} ρ = V₃₇-bound r (transport-mat C₁₅₁t44 L̂₁₅₁t44 R̂₁₅₁t44 B₃₇ eqB₁₅₁t44 (to-basis C₁₅₁t44 (leaf-coef B₁₅₁ A₁₅₁t44 C₁₅₁t44 eqA₁₅₁t44 ρ)))

--   型 45: rk = 1, e = 3, Sel = [38]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 1 片
A₁₅₁t45 : Fin 3 → Fin 4 → Trit
A₁₅₁t45 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t45 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t45 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₁ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t45 : Mat₃
L₁₅₁t45 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t45 : Mat₃
R₁₅₁t45 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t45 : Mat₃
L̂₁₅₁t45 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t45 : Mat₃
R̂₁₅₁t45 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t45 : Fin 3 → Mat₃
C₁₅₁t45 k = (mm₃ L₁₅₁t45 (mm₃ (B₅₂ k) R₁₅₁t45))
eqA₁₅₁t45 : ∀ k i j → sumFin (λ l → (A₁₅₁t45 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t45 k i j)
eqA₁₅₁t45 fzero fzero fzero = refl
eqA₁₅₁t45 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t45 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t45 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t45 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t45 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t45 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t45 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t45 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t45 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t45 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t45 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t45 (C₁₅₁t45 k)) R̂₁₅₁t45) i j ≡ (B₅₂ k i j)
eqB₁₅₁t45 fzero fzero fzero = refl
eqB₁₅₁t45 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t45 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t45 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t45 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t45 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t45 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t45 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t45 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t45 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t45 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t45 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t45 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t45 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t45 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t45 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t45 L̂₁₅₁t45 R̂₁₅₁t45 B₅₂ eqB₁₅₁t45 (to-basis C₁₅₁t45 (leaf-coef B₁₅₁ A₁₅₁t45 C₁₅₁t45 eqA₁₅₁t45 ρ)))

--   型 46: rk = 1, e = 3, Sel = [39]（1 条）; 目标轨道 52（degenerate, 界 11）; 证书叶 1 片
A₁₅₁t46 : Fin 3 → Fin 4 → Trit
A₁₅₁t46 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t46 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₀ }
A₁₅₁t46 (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ ; (fsuc (fsuc (fsuc fzero))) → T₂ }
-- R4 / R7（目标维数 3）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅₂-bound。
L₁₅₁t46 : Mat₃
L₁₅₁t46 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₁₅₁t46 : Mat₃
R₁₅₁t46 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₁₅₁t46 : Mat₃
L̂₁₅₁t46 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₁₅₁t46 : Mat₃
R̂₁₅₁t46 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₁₅₁t46 : Fin 3 → Mat₃
C₁₅₁t46 k = (mm₃ L₁₅₁t46 (mm₃ (B₅₂ k) R₁₅₁t46))
eqA₁₅₁t46 : ∀ k i j → sumFin (λ l → (A₁₅₁t46 k l) ⊗ (B₁₅₁ l i j)) ≡ (C₁₅₁t46 k i j)
eqA₁₅₁t46 fzero fzero fzero = refl
eqA₁₅₁t46 fzero fzero (fsuc fzero) = refl
eqA₁₅₁t46 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 fzero (fsuc fzero) fzero = refl
eqA₁₅₁t46 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t46 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t46 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t46 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 (fsuc fzero) fzero fzero = refl
eqA₁₅₁t46 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₁₅₁t46 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₁₅₁t46 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t46 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) fzero fzero = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₁₅₁t46 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 : ∀ k i j → (mm₃ (mm₃ L̂₁₅₁t46 (C₁₅₁t46 k)) R̂₁₅₁t46) i j ≡ (B₅₂ k i j)
eqB₁₅₁t46 fzero fzero fzero = refl
eqB₁₅₁t46 fzero fzero (fsuc fzero) = refl
eqB₁₅₁t46 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 fzero (fsuc fzero) fzero = refl
eqB₁₅₁t46 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t46 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t46 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t46 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 (fsuc fzero) fzero fzero = refl
eqB₁₅₁t46 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₁₅₁t46 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₁₅₁t46 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t46 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t46 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) fzero fzero = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₁₅₁t46 (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₁₅₁t46 : ∀ {r} → RankLE (Fin 3) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₁₅₁t46 c k) ⊗ (T₁₅₁ k y z))) r → 11 ≤ r
hyp₁₅₁t46 {r} ρ = V₅₂-bound r (transport-mat C₁₅₁t46 L̂₁₅₁t46 R̂₁₅₁t46 B₅₂ eqB₁₅₁t46 (to-basis C₁₅₁t46 (leaf-coef B₁₅₁ A₁₅₁t46 C₁₅₁t46 eqA₁₅₁t46 ρ)))

--------------------------------------------------------------------------------
-- §3 型表（NoTreeBuild.Build 的参数）; R5 + R6
--------------------------------------------------------------------------------

tyE : Fin 47 → ℕ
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
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = 3
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = 3

tyA : ∀ t → Fin (tyE t) → Fin 4 → Trit
tyA fzero = A₁₅₁t0
tyA (fsuc fzero) = A₁₅₁t1
tyA (fsuc (fsuc fzero)) = A₁₅₁t2
tyA (fsuc (fsuc (fsuc fzero))) = A₁₅₁t3
tyA (fsuc (fsuc (fsuc (fsuc fzero)))) = A₁₅₁t4
tyA (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = A₁₅₁t5
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = A₁₅₁t6
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = A₁₅₁t7
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = A₁₅₁t8
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = A₁₅₁t9
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = A₁₅₁t10
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = A₁₅₁t11
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = A₁₅₁t12
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = A₁₅₁t13
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = A₁₅₁t14
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = A₁₅₁t15
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = A₁₅₁t16
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = A₁₅₁t17
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = A₁₅₁t18
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = A₁₅₁t19
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = A₁₅₁t20
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = A₁₅₁t21
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = A₁₅₁t22
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = A₁₅₁t23
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = A₁₅₁t24
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = A₁₅₁t25
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = A₁₅₁t26
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = A₁₅₁t27
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = A₁₅₁t28
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = A₁₅₁t29
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = A₁₅₁t30
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = A₁₅₁t31
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = A₁₅₁t32
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = A₁₅₁t33
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = A₁₅₁t34
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = A₁₅₁t35
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = A₁₅₁t36
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = A₁₅₁t37
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = A₁₅₁t38
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = A₁₅₁t39
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = A₁₅₁t40
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = A₁₅₁t41
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = A₁₅₁t42
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = A₁₅₁t43
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = A₁₅₁t44
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = A₁₅₁t45
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = A₁₅₁t46

-- Sel 表（布尔查表, 搜索热路径用）
sel₁₅₁ : Fin 47 → Fin 40 → Bool
sel₁₅₁ fzero = λ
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
sel₁₅₁ (fsuc fzero) = λ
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
sel₁₅₁ (fsuc (fsuc fzero)) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc fzero))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → true
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → true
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = λ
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → true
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = λ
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) → true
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = λ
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) → true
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) → false
  }
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = λ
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) → true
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = λ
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
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) → true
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = λ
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
sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = λ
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
sel-ok₁₅₁ : ∀ t q → sel₁₅₁ t q ≡ orth? (tyE t) 4 (tyA t) (ω₁₅₁ q)
sel-ok₁₅₁ fzero = tabEq 40 (sel₁₅₁ fzero) (λ q → orth? (tyE fzero) 4 (tyA fzero) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc fzero) = tabEq 40 (sel₁₅₁ (fsuc fzero)) (λ q → orth? (tyE (fsuc fzero)) 4 (tyA (fsuc fzero)) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc fzero)) = tabEq 40 (sel₁₅₁ (fsuc (fsuc fzero))) (λ q → orth? (tyE (fsuc (fsuc fzero))) 4 (tyA (fsuc (fsuc fzero))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc fzero))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc fzero)))) (λ q → orth? (tyE (fsuc (fsuc (fsuc fzero)))) 4 (tyA (fsuc (fsuc (fsuc fzero)))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero)))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc fzero))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc fzero))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc fzero))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl
sel-ok₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = tabEq 40 (sel₁₅₁ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) 4 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))))) (ω₁₅₁ q)) refl

tyHB : Fin 47 → ℕ
tyHB fzero = 9
tyHB (fsuc fzero) = 11
tyHB (fsuc (fsuc fzero)) = 11
tyHB (fsuc (fsuc (fsuc fzero))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc fzero)))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = 6
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = 6
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = 6
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = 6
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = 11
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = 11

tyHyp : ∀ t {r} → RankLE (Fin (tyE t)) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → tyA t c k ⊗ T₁₅₁ k y z)) r → tyHB t ≤ r
tyHyp fzero = hyp₁₅₁t0
tyHyp (fsuc fzero) = hyp₁₅₁t1
tyHyp (fsuc (fsuc fzero)) = hyp₁₅₁t2
tyHyp (fsuc (fsuc (fsuc fzero))) = hyp₁₅₁t3
tyHyp (fsuc (fsuc (fsuc (fsuc fzero)))) = hyp₁₅₁t4
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = hyp₁₅₁t5
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = hyp₁₅₁t6
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = hyp₁₅₁t7
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = hyp₁₅₁t8
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = hyp₁₅₁t9
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = hyp₁₅₁t10
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = hyp₁₅₁t11
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = hyp₁₅₁t12
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = hyp₁₅₁t13
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = hyp₁₅₁t14
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = hyp₁₅₁t15
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = hyp₁₅₁t16
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = hyp₁₅₁t17
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = hyp₁₅₁t18
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = hyp₁₅₁t19
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = hyp₁₅₁t20
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = hyp₁₅₁t21
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = hyp₁₅₁t22
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = hyp₁₅₁t23
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = hyp₁₅₁t24
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = hyp₁₅₁t25
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = hyp₁₅₁t26
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = hyp₁₅₁t27
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = hyp₁₅₁t28
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = hyp₁₅₁t29
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = hyp₁₅₁t30
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))) = hyp₁₅₁t31
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))) = hyp₁₅₁t32
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))) = hyp₁₅₁t33
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))) = hyp₁₅₁t34
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))) = hyp₁₅₁t35
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))) = hyp₁₅₁t36
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t37
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t38
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t39
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t40
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t41
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t42
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t43
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t44
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t45
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))))))))))))))))))) = hyp₁₅₁t46

