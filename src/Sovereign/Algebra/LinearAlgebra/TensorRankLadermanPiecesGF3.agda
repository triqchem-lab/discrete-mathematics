{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3
-- M28: Laderman 的 23 个首因子拆成 31 个秩一片块 —— 秩预算在真实 3×3 分解上的哨兵（2026-11-28 登记）。
--
-- 数学背景
--   Laderman 的 23 项分解（M17）的首因子的矩阵秩是 1 / 2 / 3 的项数分别为 17 / 4 / 2, Σ 秩 = 17 + 8 + 6 = 31。
--   把每个首因子写成秩一矩阵之和（A = C·R, C 取主元列、R 取 RREF 的非零行）, 一共得到 31 个片块,
--   即 M27 的 `Pieces 3 31 23 (ra ρL)`。秩预算（M27 `rank-budget`）于是给出 27 ≤ 31。
--
-- 本件给出的
--   · 片块表 ℓL / rvL / ownL 与拼装等式 assembleL（由 oracle 生成, 23 × 9 = 207 条 refl + 一条荒谬子句）;
--   ① pieces-laderman : Pieces 3 31 23 (ra ρL);  ② ★ budget-laderman : 3 * 3 * 3 ≤ 31。
--
-- 诚实边界
--   · 本件不改进任何下界。27 ≤ 31 只是把 M17 / M26 / M27 接到同一个真实分解上的哨兵。
--   · 「31」是**片块数**。它等于 Σ 秩 依赖「这些首因子不能用更少的片块拼成」, 内核里没有证
--     （需要 3×3 矩阵的秩理论, 立项书 F-T5）。所以本件不声称 Laderman 分解的 Δ = 4, 只声称
--     「存在一种 31 片的拼法」。
--   · 表是数值子句: 先算后验, 缺省运行 oracle 时与文件里的块逐字对账
--     （`python3 engineering/oracle_tensor_rank_capacity_gf3.py`）。
--
-- 复用（先查后写）: raL·rank-laderman(TensorRankLadermanGF3) / RankLE·rankLE₃→idx(TensorRankIndexGF3) /
--   Pieces·rank-budget(TensorRankBudgetGF3) / oneIf(TensorRankGF3) / sumFin(GF3LaplacianN)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 where

open import Data.Nat using (ℕ; _*_; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec)
open import Data.Product using (_,_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm; oneIf)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 using (raL; rank-laderman)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE; rankLE₃→idx)
open import Sovereign.Algebra.LinearAlgebra.TensorRankBudgetGF3 using (Pieces; rank-budget)

-- record 字段不随模块按名字导出, 本地打开泛型 record
open RankLE using (ra)
open Pieces using (ℓ; rv; own; assemble)

-- BEGIN laderman-pieces —— 由 engineering/oracle_tensor_rank_capacity_gf3.py --laderman-pieces 生成, 勿手改

vec₃ : Trit → Trit → Trit → Fin 3 → Trit
vec₃ a b c fzero = a
vec₃ a b c (fsuc fzero) = b
vec₃ a b c (fsuc (fsuc fzero)) = c

-- 31 个片块的左向量
ℓL : Fin 31 → Fin 3 → Trit
ℓL fzero = vec₃ T₀ T₁ T₀
ℓL (fsuc fzero) = vec₃ T₀ T₁ T₁
ℓL (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₁
ℓL (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₂ T₀
ℓL (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₂ T₀ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₀ T₂ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₁ T₁ T₁
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₀ T₁
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₀ T₂ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₀ T₁ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₀ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₀ T₁
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₁ T₀ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = vec₃ T₀ T₀ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = vec₃ T₂ T₀ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = vec₃ T₁ T₀ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = vec₃ T₀ T₁ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = vec₃ T₀ T₁ T₁
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = vec₃ T₀ T₂ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = vec₃ T₂ T₀ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = vec₃ T₁ T₁ T₁
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = vec₃ T₀ T₂ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = vec₃ T₀ T₁ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = vec₃ T₂ T₀ T₂
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = vec₃ T₁ T₀ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = vec₃ T₁ T₀ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = vec₃ T₁ T₀ T₁
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = vec₃ T₀ T₁ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = vec₃ T₀ T₁ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = vec₃ T₁ T₀ T₀
ℓL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = vec₃ T₁ T₀ T₀

-- 31 个片块的右向量
rvL : Fin 31 → Fin 3 → Trit
rvL fzero = vec₃ T₀ T₁ T₂
rvL (fsuc fzero) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc fzero)) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc fzero))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc fzero)))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = vec₃ T₁ T₀ T₂
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = vec₃ T₁ T₀ T₂
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = vec₃ T₀ T₀ T₁
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = vec₃ T₀ T₁ T₂
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = vec₃ T₀ T₁ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = vec₃ T₁ T₀ T₀
rvL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = vec₃ T₀ T₁ T₀

-- 每个片块属于哪一项（逐项片块数 = 17 个 1、4 个 2、2 个 3, 共 31）
ownL : Fin 31 → Fin 23
ownL fzero = fzero
ownL (fsuc fzero) = (fsuc fzero)
ownL (fsuc (fsuc fzero)) = (fsuc (fsuc fzero))
ownL (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc fzero)))
ownL (fsuc (fsuc (fsuc (fsuc fzero)))) = (fsuc (fsuc (fsuc (fsuc fzero))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = (fsuc (fsuc (fsuc (fsuc fzero))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = (fsuc (fsuc (fsuc (fsuc fzero))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))
ownL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))))))))))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))))

-- 拼装等式: 指标是构造子时两边才归约, 所以按 23 × 9 = 207 种情形逐一写 refl。
assembleL : ∀ t i j → raL t (i , j) ≡ sumFin (λ u → oneIf (ownL u) t ⊗ ((ℓL u i) ⊗ (rvL u j)))
assembleL fzero fzero fzero = refl
assembleL fzero fzero (fsuc fzero) = refl
assembleL fzero fzero (fsuc (fsuc fzero)) = refl
assembleL fzero (fsuc fzero) fzero = refl
assembleL fzero (fsuc fzero) (fsuc fzero) = refl
assembleL fzero (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL fzero (fsuc (fsuc fzero)) fzero = refl
assembleL fzero (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL fzero (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc fzero) fzero fzero = refl
assembleL (fsuc fzero) fzero (fsuc fzero) = refl
assembleL (fsuc fzero) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc fzero) (fsuc fzero) fzero = refl
assembleL (fsuc fzero) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc fzero) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc fzero) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc fzero) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc fzero) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc fzero)) fzero fzero = refl
assembleL (fsuc (fsuc fzero)) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc fzero)) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc fzero)) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc fzero)) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc fzero)) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc fzero))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc fzero))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc fzero))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) fzero fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) fzero (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) fzero (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (fsuc fzero) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (fsuc fzero) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (fsuc fzero) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (fsuc (fsuc fzero)) fzero = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc fzero) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))))))))))))) (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
assembleL (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc ()))))))))))))))))))))))) i j

-- END laderman-pieces

-- Laderman 的分解在泛型谓词下
ρL : RankLE (Pos 3) (Pos 3) (Out 3) (mm 3) 23
ρL = rankLE₃→idx 3 23 rank-laderman

-- ① 31 个片块拼出全部 23 个首因子
pieces-laderman : Pieces 3 31 23 (ra ρL)
pieces-laderman = record
  { ℓ = ℓL
  ; rv = rvL
  ; own = ownL
  ; assemble = assembleL
  }

-- ★ 秩预算在 Laderman 分解上: 27 ≤ 31
budget-laderman : 3 * 3 * 3 ≤ 31
budget-laderman = rank-budget 3 23 31 ρL pieces-laderman
