{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Entry35Data — 轨道 35（d = 3, 界 12）的「不存树」条目数据（库外检查件, 2026-12-17; 由 gen_entry_notree.py 发射）。
-- 校准计划 .zcode/plans/plan-calib-151-286.md 的步骤 2; 构造器是 NoTreeBuild.Build, 检查件是 CheckEntry35。
--
-- 数学背景
--   证书里的一条 backtracking 条目: 约束行 R（6 条）的零空间 V（d = 3）, 基 B, 候选 ω = V* 的 13 个射影方向（V 的坐标）。
--   型 = 证书叶子拾起的候选方向张成的子空间 U; 叶子的泛函 A 是 U 的零化子的基; Sel = 落在 U 里的候选; 界 hb。
--   这一条: 证书叶 2663 片, 压成 19 个型（e = 1 的 6 个; 界的分布 (e, hb) → 型数 {(1, 9): 6, (2, 9): 2, (2, 10): 11}）; 目标轨道 [3, 5, 7, 11, 14]; 有转置的块 1 个。
--   内核树应由构造器复原成 3789 个节点 / 2663 片叶子 / 最深 11（Python 模拟, 登记在 expected_readings.py; CheckEntry35 对账）。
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
--   · 只是 d = 3 的一条条目, 在库外; 不改进全空间的内核下界（仍是 11, M37）。
--   · 这是生成的数据, 不打算手读; 要读的话从 CheckEntry35 的定理往上走。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Entry35Data where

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
open import Sovereign.Algebra.LinearAlgebra.TensorRankForced3GF3 using (B₅; V₅-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3 using (Bc₅; X₅; Y₅; eqBc₅)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇; V₇-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₁; V₁₁-bound)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeavesPlaneGF3 using (B₁₄; V₁₄-bound)
open import MatN using (mmN)
open import NoTreeBuild using (orth?; tabEq)

--------------------------------------------------------------------------------
-- §1 条目: 约束行、基、候选、覆盖; R1 / R2 / R3
--------------------------------------------------------------------------------

-- 约束行（证书里这条轨道的 6 条约束; 行主序 3i + j）
R₃₅ : Fin 6 → Fin 9 → Trit
R₃₅ fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₃₅ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₃₅ (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₁ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₃₅ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
R₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }

-- V 的基（约束行的零空间; lin3.nullspace 的基）
B₃₅ : Fin 3 → Mat₃
B₃₅ fzero i j = ((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero)))))
B₃₅ (fsuc fzero) i j = ((T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero))))
B₃₅ (fsuc (fsuc fzero)) i j = (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero)))))

T₃₅ : Fin 3 → Pos 3 → Out 3 → Trit
T₃₅ = ix B₃₅

-- 13 条候选限制到 V 上的泛函（V 的坐标）
ω₃₅ : Fin 13 → Fin 3 → Trit
ω₃₅ fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ }
ω₃₅ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ }
ω₃₅ (fsuc (fsuc fzero)) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ }
ω₃₅ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ }
ω₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ }

-- 基张量摊平成 9 维向量
flatB₃₅ : Fin 3 → Fin 9 → Trit
flatB₃₅ fzero fzero = B₃₅ fzero fzero fzero
flatB₃₅ fzero (fsuc fzero) = B₃₅ fzero fzero (fsuc fzero)
flatB₃₅ fzero (fsuc (fsuc fzero)) = B₃₅ fzero fzero (fsuc (fsuc fzero))
flatB₃₅ fzero (fsuc (fsuc (fsuc fzero))) = B₃₅ fzero (fsuc fzero) fzero
flatB₃₅ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = B₃₅ fzero (fsuc fzero) (fsuc fzero)
flatB₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₃₅ fzero (fsuc fzero) (fsuc (fsuc fzero))
flatB₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₃₅ fzero (fsuc (fsuc fzero)) fzero
flatB₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₃₅ fzero (fsuc (fsuc fzero)) (fsuc fzero)
flatB₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₃₅ fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₃₅ (fsuc fzero) fzero = B₃₅ (fsuc fzero) fzero fzero
flatB₃₅ (fsuc fzero) (fsuc fzero) = B₃₅ (fsuc fzero) fzero (fsuc fzero)
flatB₃₅ (fsuc fzero) (fsuc (fsuc fzero)) = B₃₅ (fsuc fzero) fzero (fsuc (fsuc fzero))
flatB₃₅ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = B₃₅ (fsuc fzero) (fsuc fzero) fzero
flatB₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₃₅ (fsuc fzero) (fsuc fzero) (fsuc fzero)
flatB₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₃₅ (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero))
flatB₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₃₅ (fsuc fzero) (fsuc (fsuc fzero)) fzero
flatB₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₃₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₃₅ (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))
flatB₃₅ (fsuc (fsuc fzero)) fzero = B₃₅ (fsuc (fsuc fzero)) fzero fzero
flatB₃₅ (fsuc (fsuc fzero)) (fsuc fzero) = B₃₅ (fsuc (fsuc fzero)) fzero (fsuc fzero)
flatB₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = B₃₅ (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero))
flatB₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = B₃₅ (fsuc (fsuc fzero)) (fsuc fzero) fzero
flatB₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = B₃₅ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero)
flatB₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = B₃₅ (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero))
flatB₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = B₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero
flatB₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = B₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero)
flatB₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = B₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero))

-- R1: 每条约束行与每个基张量正交（18 条闭等式）
rows-orth₃₅ : ∀ t k → sumFin (λ q → R₃₅ t q ⊗ flatB₃₅ k q) ≡ T₀
rows-orth₃₅ fzero fzero = refl
rows-orth₃₅ fzero (fsuc fzero) = refl
rows-orth₃₅ fzero (fsuc (fsuc fzero)) = refl
rows-orth₃₅ (fsuc fzero) fzero = refl
rows-orth₃₅ (fsuc fzero) (fsuc fzero) = refl
rows-orth₃₅ (fsuc fzero) (fsuc (fsuc fzero)) = refl
rows-orth₃₅ (fsuc (fsuc fzero)) fzero = refl
rows-orth₃₅ (fsuc (fsuc fzero)) (fsuc fzero) = refl
rows-orth₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
rows-orth₃₅ (fsuc (fsuc (fsuc fzero))) fzero = refl
rows-orth₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
rows-orth₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
rows-orth₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
rows-orth₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
rows-orth₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
rows-orth₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
rows-orth₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
rows-orth₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl

-- 9×9 的堆叠矩阵 M = [R; B]（前 6 行是约束行, 后 3 行是基张量）与它的逆
M₃₅ : Fin 9 → Fin 9 → Trit
M₃₅ fzero q = R₃₅ fzero q
M₃₅ (fsuc fzero) q = R₃₅ (fsuc fzero) q
M₃₅ (fsuc (fsuc fzero)) q = R₃₅ (fsuc (fsuc fzero)) q
M₃₅ (fsuc (fsuc (fsuc fzero))) q = R₃₅ (fsuc (fsuc (fsuc fzero))) q
M₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) q = R₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) q
M₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) q = R₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) q
M₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) q = flatB₃₅ fzero q
M₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) q = flatB₃₅ (fsuc fzero) q
M₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) q = flatB₃₅ (fsuc (fsuc fzero)) q

Minv₃₅ : Fin 9 → Fin 9 → Trit
Minv₃₅ fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc (fsuc fzero)) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc (fsuc (fsuc fzero))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₂ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₂ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₁ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₀ }
Minv₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ ; (fsuc (fsuc (fsuc fzero))) → T₀ ; (fsuc (fsuc (fsuc (fsuc fzero)))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → T₀ ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → T₁ }

-- R2: M·Minv ≡ I（81 条闭等式）⟹ 约束行的秩是 6、基张量线性无关、基张量落在零空间里 ⟹ 基张量张成零空间
basis-full₃₅ : ∀ p q → mmN 9 9 9 M₃₅ Minv₃₅ p q ≡ δc p q
basis-full₃₅ fzero fzero = refl
basis-full₃₅ fzero (fsuc fzero) = refl
basis-full₃₅ fzero (fsuc (fsuc fzero)) = refl
basis-full₃₅ fzero (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ fzero (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc fzero) fzero = refl
basis-full₃₅ (fsuc fzero) (fsuc fzero) = refl
basis-full₃₅ (fsuc fzero) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc (fsuc fzero)) fzero = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc fzero) = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) fzero = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc fzero))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc fzero)))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = refl
basis-full₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = refl

-- R3: 覆盖表——26 个非零向量各自与哪条候选成比例
az₃₅ : ∀ (a : Fin 3 → Trit) → (a fzero) ≡ T₀ → (a (fsuc fzero)) ≡ T₀ → (a (fsuc (fsuc fzero))) ≡ T₀ → ∀ k → (a k) ≡ T₀
az₃₅ a e₀ e₁ e₂ fzero = e₀
az₃₅ a e₀ e₁ e₂ (fsuc fzero) = e₁
az₃₅ a e₀ e₁ e₂ (fsuc (fsuc fzero)) = e₂

go₃₅ : (a₀ : Trit) (a₁ : Trit) (a₂ : Trit) → ∀ (a : Fin 3 → Trit) → (a fzero) ≡ a₀ → (a (fsuc fzero)) ≡ a₁ → (a (fsuc (fsuc fzero))) ≡ a₂ →
  Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₅ i k))))
go₃₅ T₀ T₀ T₀ a e₀ e₁ e₂ (k , hk) = ⊥-elim (hk (az₃₅ a e₀ e₁ e₂ k))
go₃₅ T₀ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₀ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc fzero)))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₀ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₀ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₀ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₀ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc fzero) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₀ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₀ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₁ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₀ T₀ a e₀ e₁ e₂ _ = (fzero , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₀ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₀ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₁ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc fzero))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₁ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₁ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₂ T₀ a e₀ e₁ e₂ _ = ((fsuc (fsuc fzero)) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₂ T₁ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) , T₁ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })
go₃₅ T₂ T₂ T₂ a e₀ e₁ e₂ _ = ((fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) , T₂ , λ { fzero → trans e₀ refl ; (fsuc fzero) → trans e₁ refl ; (fsuc (fsuc fzero)) → trans e₂ refl })

cov₃₅ : ∀ (a : Fin 3 → Trit) → Σ (Fin 3) (λ k → (a k) ≢ T₀) → Σ (Fin 13) (λ i → Σ Trit (λ μ → ∀ k → (a k) ≡ (μ ⊗ (ω₃₅ i k))))
cov₃₅ a (k , hk) = go₃₅ (a fzero) (a (fsuc fzero)) (a (fsuc (fsuc fzero))) a refl refl refl (k , hk)

--------------------------------------------------------------------------------
-- §2 型（19 个; 次序 = 证书里首次出现的次序, 搜索按这个次序试）: 泛函 A、Sel、界 hb、假设 hyp; R4–R7
--------------------------------------------------------------------------------

--   型 0: rk = 1, e = 2, Sel = [0]（1 条）; 目标轨道 5（forced, 界 9）; 证书叶 1263 片
A₃₅t0 : Fin 2 → Fin 3 → Trit
A₃₅t0 fzero = λ { fzero → T₀ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ }
A₃₅t0 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₅-bound。
L₃₅t0 : Mat₃
L₃₅t0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t0 : Mat₃
R₃₅t0 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t0 : Mat₃
L̂₃₅t0 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t0 : Mat₃
R̂₃₅t0 i j = ((((((T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero)))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j fzero)))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t0 : Fin 2 → Mat₃
C₃₅t0 k = (mm₃ L₃₅t0 (mm₃ (Bc₅ k) R₃₅t0))
eqA₃₅t0 : ∀ k i j → sumFin (λ l → (A₃₅t0 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t0 k i j)
eqA₃₅t0 fzero fzero fzero = refl
eqA₃₅t0 fzero fzero (fsuc fzero) = refl
eqA₃₅t0 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t0 fzero (fsuc fzero) fzero = refl
eqA₃₅t0 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t0 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t0 (fsuc fzero) fzero fzero = refl
eqA₃₅t0 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t0 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t0 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t0 (C₃₅t0 k)) R̂₃₅t0) i j ≡ (Bc₅ k i j)
eqB₃₅t0 fzero fzero fzero = refl
eqB₃₅t0 fzero fzero (fsuc fzero) = refl
eqB₃₅t0 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t0 fzero (fsuc fzero) fzero = refl
eqB₃₅t0 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t0 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t0 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t0 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t0 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t0 (fsuc fzero) fzero fzero = refl
eqB₃₅t0 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t0 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t0 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t0 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t0 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t0 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t0 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t0 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t0 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t0 {r} ρ = V₅-bound r (transport-mat Bc₅ X₅ Y₅ B₅ eqBc₅ (to-basis Bc₅ (transport-mat C₃₅t0 L̂₃₅t0 R̂₃₅t0 Bc₅ eqB₃₅t0 (to-basis C₃₅t0 (leaf-coef B₃₅ A₃₅t0 C₃₅t0 eqA₃₅t0 ρ)))))

--   型 1: rk = 1, e = 2, Sel = [1]（1 条）; 目标轨道 7（flatten, 界 9）; 证书叶 421 片
A₃₅t1 : Fin 2 → Fin 3 → Trit
A₃₅t1 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t1 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₇-bound。
L₃₅t1 : Mat₃
L₃₅t1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t1 : Mat₃
R₃₅t1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
L̂₃₅t1 : Mat₃
L̂₃₅t1 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t1 : Mat₃
R̂₃₅t1 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc fzero)))))
C₃₅t1 : Fin 2 → Mat₃
C₃₅t1 k = (tr₃ (mm₃ L₃₅t1 (mm₃ (B₇ k) R₃₅t1)))
eqA₃₅t1 : ∀ k i j → sumFin (λ l → (A₃₅t1 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t1 k i j)
eqA₃₅t1 fzero fzero fzero = refl
eqA₃₅t1 fzero fzero (fsuc fzero) = refl
eqA₃₅t1 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t1 fzero (fsuc fzero) fzero = refl
eqA₃₅t1 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t1 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t1 (fsuc fzero) fzero fzero = refl
eqA₃₅t1 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t1 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t1 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t1 (tr₃ (C₃₅t1 k))) R̂₃₅t1) i j ≡ (B₇ k i j)
eqB₃₅t1 fzero fzero fzero = refl
eqB₃₅t1 fzero fzero (fsuc fzero) = refl
eqB₃₅t1 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t1 fzero (fsuc fzero) fzero = refl
eqB₃₅t1 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t1 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t1 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t1 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t1 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t1 (fsuc fzero) fzero fzero = refl
eqB₃₅t1 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t1 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t1 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t1 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t1 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t1 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t1 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t1 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t1 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t1 {r} ρ = V₇-bound r (transport-matᵀ C₃₅t1 L̂₃₅t1 R̂₃₅t1 B₇ eqB₃₅t1 (to-basis C₃₅t1 (leaf-coef B₃₅ A₃₅t1 C₃₅t1 eqA₃₅t1 ρ)))

--   型 2: rk = 1, e = 2, Sel = [2]（1 条）; 目标轨道 11（backtracking, 界 10）; 证书叶 95 片
A₃₅t2 : Fin 2 → Fin 3 → Trit
A₃₅t2 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ }
A₃₅t2 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₁-bound。
L₃₅t2 : Mat₃
L₃₅t2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t2 : Mat₃
R₃₅t2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t2 : Mat₃
L̂₃₅t2 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t2 : Mat₃
R̂₃₅t2 i j = (((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t2 : Fin 2 → Mat₃
C₃₅t2 k = (mm₃ L₃₅t2 (mm₃ (B₁₁ k) R₃₅t2))
eqA₃₅t2 : ∀ k i j → sumFin (λ l → (A₃₅t2 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t2 k i j)
eqA₃₅t2 fzero fzero fzero = refl
eqA₃₅t2 fzero fzero (fsuc fzero) = refl
eqA₃₅t2 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t2 fzero (fsuc fzero) fzero = refl
eqA₃₅t2 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t2 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t2 (fsuc fzero) fzero fzero = refl
eqA₃₅t2 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t2 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t2 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t2 (C₃₅t2 k)) R̂₃₅t2) i j ≡ (B₁₁ k i j)
eqB₃₅t2 fzero fzero fzero = refl
eqB₃₅t2 fzero fzero (fsuc fzero) = refl
eqB₃₅t2 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t2 fzero (fsuc fzero) fzero = refl
eqB₃₅t2 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t2 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t2 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t2 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t2 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t2 (fsuc fzero) fzero fzero = refl
eqB₃₅t2 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t2 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t2 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t2 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t2 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t2 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t2 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t2 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t2 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t2 {r} ρ = V₁₁-bound r (transport-mat C₃₅t2 L̂₃₅t2 R̂₃₅t2 B₁₁ eqB₃₅t2 (to-basis C₃₅t2 (leaf-coef B₃₅ A₃₅t2 C₃₅t2 eqA₃₅t2 ρ)))

--   型 3: rk = 1, e = 2, Sel = [3]（1 条）; 目标轨道 11（backtracking, 界 10）; 证书叶 61 片
A₃₅t3 : Fin 2 → Fin 3 → Trit
A₃₅t3 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t3 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₁-bound。
L₃₅t3 : Mat₃
L₃₅t3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t3 : Mat₃
R₃₅t3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t3 : Mat₃
L̂₃₅t3 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t3 : Mat₃
R̂₃₅t3 i j = (((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t3 : Fin 2 → Mat₃
C₃₅t3 k = (mm₃ L₃₅t3 (mm₃ (B₁₁ k) R₃₅t3))
eqA₃₅t3 : ∀ k i j → sumFin (λ l → (A₃₅t3 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t3 k i j)
eqA₃₅t3 fzero fzero fzero = refl
eqA₃₅t3 fzero fzero (fsuc fzero) = refl
eqA₃₅t3 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t3 fzero (fsuc fzero) fzero = refl
eqA₃₅t3 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t3 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t3 (fsuc fzero) fzero fzero = refl
eqA₃₅t3 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t3 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t3 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t3 (C₃₅t3 k)) R̂₃₅t3) i j ≡ (B₁₁ k i j)
eqB₃₅t3 fzero fzero fzero = refl
eqB₃₅t3 fzero fzero (fsuc fzero) = refl
eqB₃₅t3 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t3 fzero (fsuc fzero) fzero = refl
eqB₃₅t3 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t3 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t3 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t3 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t3 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t3 (fsuc fzero) fzero fzero = refl
eqB₃₅t3 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t3 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t3 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t3 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t3 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t3 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t3 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t3 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t3 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t3 {r} ρ = V₁₁-bound r (transport-mat C₃₅t3 L̂₃₅t3 R̂₃₅t3 B₁₁ eqB₃₅t3 (to-basis C₃₅t3 (leaf-coef B₃₅ A₃₅t3 C₃₅t3 eqA₃₅t3 ρ)))

--   型 4: rk = 1, e = 2, Sel = [4]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 104 片
A₃₅t4 : Fin 2 → Fin 3 → Trit
A₃₅t4 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ }
A₃₅t4 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t4 : Mat₃
L₃₅t4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t4 : Mat₃
R₃₅t4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t4 : Mat₃
L̂₃₅t4 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t4 : Mat₃
R̂₃₅t4 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t4 : Fin 2 → Mat₃
C₃₅t4 k = (mm₃ L₃₅t4 (mm₃ (B₁₄ k) R₃₅t4))
eqA₃₅t4 : ∀ k i j → sumFin (λ l → (A₃₅t4 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t4 k i j)
eqA₃₅t4 fzero fzero fzero = refl
eqA₃₅t4 fzero fzero (fsuc fzero) = refl
eqA₃₅t4 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t4 fzero (fsuc fzero) fzero = refl
eqA₃₅t4 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t4 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t4 (fsuc fzero) fzero fzero = refl
eqA₃₅t4 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t4 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t4 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t4 (C₃₅t4 k)) R̂₃₅t4) i j ≡ (B₁₄ k i j)
eqB₃₅t4 fzero fzero fzero = refl
eqB₃₅t4 fzero fzero (fsuc fzero) = refl
eqB₃₅t4 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t4 fzero (fsuc fzero) fzero = refl
eqB₃₅t4 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t4 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t4 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t4 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t4 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t4 (fsuc fzero) fzero fzero = refl
eqB₃₅t4 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t4 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t4 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t4 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t4 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t4 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t4 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t4 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t4 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t4 {r} ρ = V₁₄-bound r (transport-mat C₃₅t4 L̂₃₅t4 R̂₃₅t4 B₁₄ eqB₃₅t4 (to-basis C₃₅t4 (leaf-coef B₃₅ A₃₅t4 C₃₅t4 eqA₃₅t4 ρ)))

--   型 5: rk = 1, e = 2, Sel = [5]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 61 片
A₃₅t5 : Fin 2 → Fin 3 → Trit
A₃₅t5 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t5 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t5 : Mat₃
L₃₅t5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t5 : Mat₃
R₃₅t5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t5 : Mat₃
L̂₃₅t5 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t5 : Mat₃
R̂₃₅t5 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t5 : Fin 2 → Mat₃
C₃₅t5 k = (mm₃ L₃₅t5 (mm₃ (B₁₄ k) R₃₅t5))
eqA₃₅t5 : ∀ k i j → sumFin (λ l → (A₃₅t5 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t5 k i j)
eqA₃₅t5 fzero fzero fzero = refl
eqA₃₅t5 fzero fzero (fsuc fzero) = refl
eqA₃₅t5 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t5 fzero (fsuc fzero) fzero = refl
eqA₃₅t5 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t5 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t5 (fsuc fzero) fzero fzero = refl
eqA₃₅t5 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t5 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t5 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t5 (C₃₅t5 k)) R̂₃₅t5) i j ≡ (B₁₄ k i j)
eqB₃₅t5 fzero fzero fzero = refl
eqB₃₅t5 fzero fzero (fsuc fzero) = refl
eqB₃₅t5 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t5 fzero (fsuc fzero) fzero = refl
eqB₃₅t5 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t5 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t5 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t5 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t5 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t5 (fsuc fzero) fzero fzero = refl
eqB₃₅t5 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t5 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t5 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t5 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t5 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t5 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t5 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t5 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t5 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t5 {r} ρ = V₁₄-bound r (transport-mat C₃₅t5 L̂₃₅t5 R̂₃₅t5 B₁₄ eqB₃₅t5 (to-basis C₃₅t5 (leaf-coef B₃₅ A₃₅t5 C₃₅t5 eqA₃₅t5 ρ)))

--   型 6: rk = 1, e = 2, Sel = [6]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 36 片
A₃₅t6 : Fin 2 → Fin 3 → Trit
A₃₅t6 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t6 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t6 : Mat₃
L₃₅t6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t6 : Mat₃
R₃₅t6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t6 : Mat₃
L̂₃₅t6 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t6 : Mat₃
R̂₃₅t6 i j = (((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t6 : Fin 2 → Mat₃
C₃₅t6 k = (mm₃ L₃₅t6 (mm₃ (B₁₄ k) R₃₅t6))
eqA₃₅t6 : ∀ k i j → sumFin (λ l → (A₃₅t6 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t6 k i j)
eqA₃₅t6 fzero fzero fzero = refl
eqA₃₅t6 fzero fzero (fsuc fzero) = refl
eqA₃₅t6 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t6 fzero (fsuc fzero) fzero = refl
eqA₃₅t6 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t6 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t6 (fsuc fzero) fzero fzero = refl
eqA₃₅t6 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t6 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t6 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t6 (C₃₅t6 k)) R̂₃₅t6) i j ≡ (B₁₄ k i j)
eqB₃₅t6 fzero fzero fzero = refl
eqB₃₅t6 fzero fzero (fsuc fzero) = refl
eqB₃₅t6 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t6 fzero (fsuc fzero) fzero = refl
eqB₃₅t6 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t6 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t6 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t6 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t6 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t6 (fsuc fzero) fzero fzero = refl
eqB₃₅t6 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t6 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t6 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t6 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t6 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t6 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t6 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t6 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t6 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t6 {r} ρ = V₁₄-bound r (transport-mat C₃₅t6 L̂₃₅t6 R̂₃₅t6 B₁₄ eqB₃₅t6 (to-basis C₃₅t6 (leaf-coef B₃₅ A₃₅t6 C₃₅t6 eqA₃₅t6 ρ)))

--   型 7: rk = 2, e = 1, Sel = [3, 5, 7, 12]（4 条）; 目标轨道 3（flatten, 界 9）; 证书叶 94 片
A₃₅t7 : Fin 1 → Fin 3 → Trit
A₃₅t7 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₁ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₃₅t7 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t7 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t7 = line-bound≡ B₃₅ A₃₅t7 9 refl

--   型 8: rk = 2, e = 1, Sel = [2, 6, 7, 11]（4 条）; 目标轨道 3（flatten, 界 9）; 证书叶 94 片
A₃₅t8 : Fin 1 → Fin 3 → Trit
A₃₅t8 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₃₅t8 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t8 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t8 = line-bound≡ B₃₅ A₃₅t8 9 refl

--   型 9: rk = 1, e = 2, Sel = [7]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 32 片
A₃₅t9 : Fin 2 → Fin 3 → Trit
A₃₅t9 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ }
A₃₅t9 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t9 : Mat₃
L₃₅t9 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t9 : Mat₃
R₃₅t9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t9 : Mat₃
L̂₃₅t9 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t9 : Mat₃
R̂₃₅t9 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t9 : Fin 2 → Mat₃
C₃₅t9 k = (mm₃ L₃₅t9 (mm₃ (B₁₄ k) R₃₅t9))
eqA₃₅t9 : ∀ k i j → sumFin (λ l → (A₃₅t9 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t9 k i j)
eqA₃₅t9 fzero fzero fzero = refl
eqA₃₅t9 fzero fzero (fsuc fzero) = refl
eqA₃₅t9 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t9 fzero (fsuc fzero) fzero = refl
eqA₃₅t9 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t9 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t9 (fsuc fzero) fzero fzero = refl
eqA₃₅t9 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t9 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t9 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t9 (C₃₅t9 k)) R̂₃₅t9) i j ≡ (B₁₄ k i j)
eqB₃₅t9 fzero fzero fzero = refl
eqB₃₅t9 fzero fzero (fsuc fzero) = refl
eqB₃₅t9 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t9 fzero (fsuc fzero) fzero = refl
eqB₃₅t9 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t9 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t9 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t9 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t9 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t9 (fsuc fzero) fzero fzero = refl
eqB₃₅t9 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t9 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t9 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t9 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t9 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t9 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t9 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t9 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t9 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t9 {r} ρ = V₁₄-bound r (transport-mat C₃₅t9 L̂₃₅t9 R̂₃₅t9 B₁₄ eqB₃₅t9 (to-basis C₃₅t9 (leaf-coef B₃₅ A₃₅t9 C₃₅t9 eqA₃₅t9 ρ)))

--   型 10: rk = 2, e = 1, Sel = [2, 4, 8, 12]（4 条）; 目标轨道 3（flatten, 界 9）; 证书叶 107 片
A₃₅t10 : Fin 1 → Fin 3 → Trit
A₃₅t10 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₀ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₃₅t10 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t10 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t10 = line-bound≡ B₃₅ A₃₅t10 9 refl

--   型 11: rk = 2, e = 1, Sel = [3, 6, 8, 10]（4 条）; 目标轨道 3（flatten, 界 9）; 证书叶 80 片
A₃₅t11 : Fin 1 → Fin 3 → Trit
A₃₅t11 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₂ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₃₅t11 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t11 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t11 = line-bound≡ B₃₅ A₃₅t11 9 refl

--   型 12: rk = 1, e = 2, Sel = [8]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 16 片
A₃₅t12 : Fin 2 → Fin 3 → Trit
A₃₅t12 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t12 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t12 : Mat₃
L₃₅t12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t12 : Mat₃
R₃₅t12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t12 : Mat₃
L̂₃₅t12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t12 : Mat₃
R̂₃₅t12 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t12 : Fin 2 → Mat₃
C₃₅t12 k = (mm₃ L₃₅t12 (mm₃ (B₁₄ k) R₃₅t12))
eqA₃₅t12 : ∀ k i j → sumFin (λ l → (A₃₅t12 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t12 k i j)
eqA₃₅t12 fzero fzero fzero = refl
eqA₃₅t12 fzero fzero (fsuc fzero) = refl
eqA₃₅t12 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t12 fzero (fsuc fzero) fzero = refl
eqA₃₅t12 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t12 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t12 (fsuc fzero) fzero fzero = refl
eqA₃₅t12 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t12 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t12 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t12 (C₃₅t12 k)) R̂₃₅t12) i j ≡ (B₁₄ k i j)
eqB₃₅t12 fzero fzero fzero = refl
eqB₃₅t12 fzero fzero (fsuc fzero) = refl
eqB₃₅t12 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t12 fzero (fsuc fzero) fzero = refl
eqB₃₅t12 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t12 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t12 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t12 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t12 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t12 (fsuc fzero) fzero fzero = refl
eqB₃₅t12 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t12 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t12 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t12 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t12 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t12 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t12 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t12 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t12 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t12 {r} ρ = V₁₄-bound r (transport-mat C₃₅t12 L̂₃₅t12 R̂₃₅t12 B₁₄ eqB₃₅t12 (to-basis C₃₅t12 (leaf-coef B₃₅ A₃₅t12 C₃₅t12 eqA₃₅t12 ρ)))

--   型 13: rk = 2, e = 1, Sel = [3, 4, 9, 11]（4 条）; 目标轨道 3（flatten, 界 9）; 证书叶 94 片
A₃₅t13 : Fin 1 → Fin 3 → Trit
A₃₅t13 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₁ ; (fsuc (fsuc fzero)) → T₀ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₃₅t13 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t13 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t13 = line-bound≡ B₃₅ A₃₅t13 9 refl

--   型 14: rk = 2, e = 1, Sel = [2, 5, 9, 10]（4 条）; 目标轨道 3（flatten, 界 9）; 证书叶 90 片
A₃₅t14 : Fin 1 → Fin 3 → Trit
A₃₅t14 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
-- R7（目标维数 1）: 不搬运, 库里的 line-bound≡——任何直线上张量至少 3·秩项, 矩阵的秩由内核算
hyp₃₅t14 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t14 c k) ⊗ (T₃₅ k y z))) r → 9 ≤ r
hyp₃₅t14 = line-bound≡ B₃₅ A₃₅t14 9 refl

--   型 15: rk = 1, e = 2, Sel = [9]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 8 片
A₃₅t15 : Fin 2 → Fin 3 → Trit
A₃₅t15 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t15 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₂ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t15 : Mat₃
L₃₅t15 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t15 : Mat₃
R₃₅t15 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t15 : Mat₃
L̂₃₅t15 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t15 : Mat₃
R̂₃₅t15 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t15 : Fin 2 → Mat₃
C₃₅t15 k = (mm₃ L₃₅t15 (mm₃ (B₁₄ k) R₃₅t15))
eqA₃₅t15 : ∀ k i j → sumFin (λ l → (A₃₅t15 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t15 k i j)
eqA₃₅t15 fzero fzero fzero = refl
eqA₃₅t15 fzero fzero (fsuc fzero) = refl
eqA₃₅t15 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t15 fzero (fsuc fzero) fzero = refl
eqA₃₅t15 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t15 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t15 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t15 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t15 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t15 (fsuc fzero) fzero fzero = refl
eqA₃₅t15 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t15 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t15 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t15 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t15 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t15 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t15 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t15 (C₃₅t15 k)) R̂₃₅t15) i j ≡ (B₁₄ k i j)
eqB₃₅t15 fzero fzero fzero = refl
eqB₃₅t15 fzero fzero (fsuc fzero) = refl
eqB₃₅t15 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t15 fzero (fsuc fzero) fzero = refl
eqB₃₅t15 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t15 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t15 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t15 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t15 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t15 (fsuc fzero) fzero fzero = refl
eqB₃₅t15 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t15 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t15 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t15 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t15 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t15 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t15 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t15 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t15 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t15 {r} ρ = V₁₄-bound r (transport-mat C₃₅t15 L̂₃₅t15 R̂₃₅t15 B₁₄ eqB₃₅t15 (to-basis C₃₅t15 (leaf-coef B₃₅ A₃₅t15 C₃₅t15 eqA₃₅t15 ρ)))

--   型 16: rk = 1, e = 2, Sel = [10]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 4 片
A₃₅t16 : Fin 2 → Fin 3 → Trit
A₃₅t16 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₀ }
A₃₅t16 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t16 : Mat₃
L₃₅t16 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t16 : Mat₃
R₃₅t16 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t16 : Mat₃
L̂₃₅t16 i j = (((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t16 : Mat₃
R̂₃₅t16 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t16 : Fin 2 → Mat₃
C₃₅t16 k = (mm₃ L₃₅t16 (mm₃ (B₁₄ k) R₃₅t16))
eqA₃₅t16 : ∀ k i j → sumFin (λ l → (A₃₅t16 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t16 k i j)
eqA₃₅t16 fzero fzero fzero = refl
eqA₃₅t16 fzero fzero (fsuc fzero) = refl
eqA₃₅t16 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t16 fzero (fsuc fzero) fzero = refl
eqA₃₅t16 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t16 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t16 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t16 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t16 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t16 (fsuc fzero) fzero fzero = refl
eqA₃₅t16 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t16 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t16 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t16 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t16 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t16 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t16 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t16 (C₃₅t16 k)) R̂₃₅t16) i j ≡ (B₁₄ k i j)
eqB₃₅t16 fzero fzero fzero = refl
eqB₃₅t16 fzero fzero (fsuc fzero) = refl
eqB₃₅t16 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t16 fzero (fsuc fzero) fzero = refl
eqB₃₅t16 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t16 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t16 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t16 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t16 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t16 (fsuc fzero) fzero fzero = refl
eqB₃₅t16 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t16 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t16 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t16 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t16 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t16 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t16 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t16 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t16 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t16 {r} ρ = V₁₄-bound r (transport-mat C₃₅t16 L̂₃₅t16 R̂₃₅t16 B₁₄ eqB₃₅t16 (to-basis C₃₅t16 (leaf-coef B₃₅ A₃₅t16 C₃₅t16 eqA₃₅t16 ρ)))

--   型 17: rk = 1, e = 2, Sel = [11]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 2 片
A₃₅t17 : Fin 2 → Fin 3 → Trit
A₃₅t17 fzero = λ { fzero → T₁ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t17 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t17 : Mat₃
L₃₅t17 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t17 : Mat₃
R₃₅t17 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t17 : Mat₃
L̂₃₅t17 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t17 : Mat₃
R̂₃₅t17 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t17 : Fin 2 → Mat₃
C₃₅t17 k = (mm₃ L₃₅t17 (mm₃ (B₁₄ k) R₃₅t17))
eqA₃₅t17 : ∀ k i j → sumFin (λ l → (A₃₅t17 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t17 k i j)
eqA₃₅t17 fzero fzero fzero = refl
eqA₃₅t17 fzero fzero (fsuc fzero) = refl
eqA₃₅t17 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t17 fzero (fsuc fzero) fzero = refl
eqA₃₅t17 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t17 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t17 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t17 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t17 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t17 (fsuc fzero) fzero fzero = refl
eqA₃₅t17 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t17 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t17 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t17 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t17 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t17 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t17 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t17 (C₃₅t17 k)) R̂₃₅t17) i j ≡ (B₁₄ k i j)
eqB₃₅t17 fzero fzero fzero = refl
eqB₃₅t17 fzero fzero (fsuc fzero) = refl
eqB₃₅t17 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t17 fzero (fsuc fzero) fzero = refl
eqB₃₅t17 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t17 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t17 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t17 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t17 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t17 (fsuc fzero) fzero fzero = refl
eqB₃₅t17 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t17 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t17 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t17 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t17 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t17 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t17 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t17 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t17 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t17 {r} ρ = V₁₄-bound r (transport-mat C₃₅t17 L̂₃₅t17 R̂₃₅t17 B₁₄ eqB₃₅t17 (to-basis C₃₅t17 (leaf-coef B₃₅ A₃₅t17 C₃₅t17 eqA₃₅t17 ρ)))

--   型 18: rk = 1, e = 2, Sel = [12]（1 条）; 目标轨道 14（backtracking, 界 10）; 证书叶 1 片
A₃₅t18 : Fin 2 → Fin 3 → Trit
A₃₅t18 fzero = λ { fzero → T₂ ; (fsuc fzero) → T₀ ; (fsuc (fsuc fzero)) → T₁ }
A₃₅t18 (fsuc fzero) = λ { fzero → T₀ ; (fsuc fzero) → T₂ ; (fsuc (fsuc fzero)) → T₁ }
-- R4 / R7（目标维数 2）: L = q_lᵀ, R = s_r⁻ᵀ, L̂、R̂ 是它们的逆, C_k = L·B<目标>_k·R（有转置的取转置）, A 是 C 在 V 的基上的坐标;
--   闭项矩阵等式 eqA、eqB 由内核归约核对, 再经 M54 的搬运链到库定理 V₁₄-bound。
L₃₅t18 : Mat₃
L₃₅t18 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R₃₅t18 : Mat₃
R₃₅t18 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
L̂₃₅t18 : Mat₃
L̂₃₅t18 i j = ((((T₁ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₁ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j fzero)))) ⊕ (T₁ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
R̂₃₅t18 : Mat₃
R̂₃₅t18 i j = ((((T₂ ⊗ ((δc i fzero) ⊗ (δc j fzero))) ⊕ (T₂ ⊗ ((δc i fzero) ⊗ (δc j (fsuc (fsuc fzero)))))) ⊕ (T₂ ⊗ ((δc i (fsuc fzero)) ⊗ (δc j (fsuc fzero))))) ⊕ (T₂ ⊗ ((δc i (fsuc (fsuc fzero))) ⊗ (δc j (fsuc (fsuc fzero))))))
C₃₅t18 : Fin 2 → Mat₃
C₃₅t18 k = (mm₃ L₃₅t18 (mm₃ (B₁₄ k) R₃₅t18))
eqA₃₅t18 : ∀ k i j → sumFin (λ l → (A₃₅t18 k l) ⊗ (B₃₅ l i j)) ≡ (C₃₅t18 k i j)
eqA₃₅t18 fzero fzero fzero = refl
eqA₃₅t18 fzero fzero (fsuc fzero) = refl
eqA₃₅t18 fzero fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t18 fzero (fsuc fzero) fzero = refl
eqA₃₅t18 fzero (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t18 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t18 fzero (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t18 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t18 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqA₃₅t18 (fsuc fzero) fzero fzero = refl
eqA₃₅t18 (fsuc fzero) fzero (fsuc fzero) = refl
eqA₃₅t18 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqA₃₅t18 (fsuc fzero) (fsuc fzero) fzero = refl
eqA₃₅t18 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqA₃₅t18 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqA₃₅t18 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqA₃₅t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqA₃₅t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t18 : ∀ k i j → (mm₃ (mm₃ L̂₃₅t18 (C₃₅t18 k)) R̂₃₅t18) i j ≡ (B₁₄ k i j)
eqB₃₅t18 fzero fzero fzero = refl
eqB₃₅t18 fzero fzero (fsuc fzero) = refl
eqB₃₅t18 fzero fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t18 fzero (fsuc fzero) fzero = refl
eqB₃₅t18 fzero (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t18 fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t18 fzero (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t18 fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t18 fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
eqB₃₅t18 (fsuc fzero) fzero fzero = refl
eqB₃₅t18 (fsuc fzero) fzero (fsuc fzero) = refl
eqB₃₅t18 (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
eqB₃₅t18 (fsuc fzero) (fsuc fzero) fzero = refl
eqB₃₅t18 (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
eqB₃₅t18 (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
eqB₃₅t18 (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
eqB₃₅t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
eqB₃₅t18 (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
hyp₃₅t18 : ∀ {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₃₅t18 c k) ⊗ (T₃₅ k y z))) r → 10 ≤ r
hyp₃₅t18 {r} ρ = V₁₄-bound r (transport-mat C₃₅t18 L̂₃₅t18 R̂₃₅t18 B₁₄ eqB₃₅t18 (to-basis C₃₅t18 (leaf-coef B₃₅ A₃₅t18 C₃₅t18 eqA₃₅t18 ρ)))

--------------------------------------------------------------------------------
-- §3 型表（NoTreeBuild.Build 的参数）; R5 + R6
--------------------------------------------------------------------------------

tyE : Fin 19 → ℕ
tyE fzero = 2
tyE (fsuc fzero) = 2
tyE (fsuc (fsuc fzero)) = 2
tyE (fsuc (fsuc (fsuc fzero))) = 2
tyE (fsuc (fsuc (fsuc (fsuc fzero)))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = 1
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = 2
tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = 2

tyA : ∀ t → Fin (tyE t) → Fin 3 → Trit
tyA fzero = A₃₅t0
tyA (fsuc fzero) = A₃₅t1
tyA (fsuc (fsuc fzero)) = A₃₅t2
tyA (fsuc (fsuc (fsuc fzero))) = A₃₅t3
tyA (fsuc (fsuc (fsuc (fsuc fzero)))) = A₃₅t4
tyA (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = A₃₅t5
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = A₃₅t6
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = A₃₅t7
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = A₃₅t8
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = A₃₅t9
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = A₃₅t10
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = A₃₅t11
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = A₃₅t12
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = A₃₅t13
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = A₃₅t14
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = A₃₅t15
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = A₃₅t16
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = A₃₅t17
tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = A₃₅t18

-- Sel 表（布尔查表, 搜索热路径用）
sel₃₅ : Fin 19 → Fin 13 → Bool
sel₃₅ fzero = λ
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
  }
sel₃₅ (fsuc fzero) = λ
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
  }
sel₃₅ (fsuc (fsuc fzero)) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc fzero))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → true
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → true
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → true
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → false
  ; (fsuc (fsuc (fsuc fzero))) → true
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = λ
  { fzero → false
  ; (fsuc fzero) → false
  ; (fsuc (fsuc fzero)) → true
  ; (fsuc (fsuc (fsuc fzero))) → false
  ; (fsuc (fsuc (fsuc (fsuc fzero)))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) → true
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) → false
  ; (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) → false
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = λ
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
  }
sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = λ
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
  }

-- R5 + R6: Sel 恰等于被 A 零化的候选。每个型一条闭项: 内核把全部 13 格求值再比较。
sel-ok₃₅ : ∀ t q → sel₃₅ t q ≡ orth? (tyE t) 3 (tyA t) (ω₃₅ q)
sel-ok₃₅ fzero = tabEq 13 (sel₃₅ fzero) (λ q → orth? (tyE fzero) 3 (tyA fzero) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc fzero) = tabEq 13 (sel₃₅ (fsuc fzero)) (λ q → orth? (tyE (fsuc fzero)) 3 (tyA (fsuc fzero)) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc fzero)) = tabEq 13 (sel₃₅ (fsuc (fsuc fzero))) (λ q → orth? (tyE (fsuc (fsuc fzero))) 3 (tyA (fsuc (fsuc fzero))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc fzero))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc fzero)))) (λ q → orth? (tyE (fsuc (fsuc (fsuc fzero)))) 3 (tyA (fsuc (fsuc (fsuc fzero)))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc fzero)))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc fzero))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc fzero))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc fzero))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (ω₃₅ q)) refl
sel-ok₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = tabEq 13 (sel₃₅ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (λ q → orth? (tyE (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) 3 (tyA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (ω₃₅ q)) refl

tyHB : Fin 19 → ℕ
tyHB fzero = 9
tyHB (fsuc fzero) = 9
tyHB (fsuc (fsuc fzero)) = 10
tyHB (fsuc (fsuc (fsuc fzero))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc fzero)))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = 9
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = 10
tyHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = 10

tyHyp : ∀ t {r} → RankLE (Fin (tyE t)) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → tyA t c k ⊗ T₃₅ k y z)) r → tyHB t ≤ r
tyHyp fzero = hyp₃₅t0
tyHyp (fsuc fzero) = hyp₃₅t1
tyHyp (fsuc (fsuc fzero)) = hyp₃₅t2
tyHyp (fsuc (fsuc (fsuc fzero))) = hyp₃₅t3
tyHyp (fsuc (fsuc (fsuc (fsuc fzero)))) = hyp₃₅t4
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = hyp₃₅t5
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = hyp₃₅t6
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = hyp₃₅t7
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = hyp₃₅t8
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = hyp₃₅t9
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = hyp₃₅t10
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = hyp₃₅t11
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = hyp₃₅t12
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = hyp₃₅t13
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = hyp₃₅t14
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = hyp₃₅t15
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = hyp₃₅t16
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = hyp₃₅t17
tyHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = hyp₃₅t18

