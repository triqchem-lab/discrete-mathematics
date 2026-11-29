{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65Part2GF3
-- M55 重条目分册 65 的树的第 2 部分（810 片叶子）: 一棵大树拆成几个模块, 单个模块的编译峰值内存才小得了。
-- 共享数据在 TensorRankLeaves3Heavy65DataGF3; 主模块 TensorRankLeaves3Heavy65GF3 把各部分接回去并给出 V₆₅-bound。
-- 这里只有这片子树的叶子的定义与子树本身（M49 的 ★ upto / leaf′ / leaf）。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy65Part2GF3 where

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
-- 树的第 2 部分: 810 片叶子, 1 棵子树。每片叶子的定义（A / M / orth / s）写在它所在的子树前面。
--------------------------------------------------------------------------------

-- 子树 0: 路径 (12), 810 片叶子
--   叶 1168: 路径 (12, 0, 0, 0), 选格 [1, 2, 3], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1168 : Fin 3 → Fin 1
s₆₅ₗ1168 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1169: 路径 (12, 1, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1169 : Fin 3 → Fin 1
s₆₅ₗ1169 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1170: 路径 (12, 1, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1170 : Fin 3 → Fin 1
s₆₅ₗ1170 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1171: 路径 (12, 1, 1, 1), 选格 [1, 2, 3], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1171 : Fin 3 → Fin 1
s₆₅ₗ1171 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1172: 路径 (12, 2), 选格 [1], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1172 : Fin 1 → Fin 1
s₆₅ₗ1172 = (λ { fzero → fzero })

--   叶 1173: 路径 (12, 3), 选格 [1], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1173 : Fin 1 → Fin 1
s₆₅ₗ1173 = (λ { fzero → fzero })

--   叶 1174: 路径 (12, 4, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1174 : Fin 3 → Fin 1
s₆₅ₗ1174 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1175: 路径 (12, 4, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1175 : Fin 3 → Fin 1
s₆₅ₗ1175 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1176: 路径 (12, 4, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1176 : Fin 3 → Fin 1
s₆₅ₗ1176 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1177: 路径 (12, 4, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1177 : Fin 3 → Fin 1
s₆₅ₗ1177 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1178: 路径 (12, 4, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1178 : Fin 1 → Fin 1
s₆₅ₗ1178 = (λ { fzero → fzero })

--   叶 1179: 路径 (12, 4, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1179 : Fin 1 → Fin 1
s₆₅ₗ1179 = (λ { fzero → fzero })

--   叶 1180: 路径 (12, 4, 4), 选格 [1, 2], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1180 : Fin 2 → Fin 1
s₆₅ₗ1180 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1181: 路径 (12, 5, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1181 : Fin 3 → Fin 1
s₆₅ₗ1181 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1182: 路径 (12, 5, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1182 : Fin 3 → Fin 1
s₆₅ₗ1182 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1183: 路径 (12, 5, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1183 : Fin 3 → Fin 1
s₆₅ₗ1183 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1184: 路径 (12, 5, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1184 : Fin 3 → Fin 1
s₆₅ₗ1184 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1185: 路径 (12, 5, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1185 : Fin 1 → Fin 1
s₆₅ₗ1185 = (λ { fzero → fzero })

--   叶 1186: 路径 (12, 5, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1186 : Fin 1 → Fin 1
s₆₅ₗ1186 = (λ { fzero → fzero })

--   叶 1187: 路径 (12, 5, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1187 : Fin 3 → Fin 1
s₆₅ₗ1187 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1188: 路径 (12, 5, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1188 : Fin 3 → Fin 1
s₆₅ₗ1188 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1189: 路径 (12, 5, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1189 : Fin 3 → Fin 1
s₆₅ₗ1189 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1190: 路径 (12, 5, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1190 : Fin 3 → Fin 1
s₆₅ₗ1190 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1191: 路径 (12, 5, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1191 : Fin 1 → Fin 1
s₆₅ₗ1191 = (λ { fzero → fzero })

--   叶 1192: 路径 (12, 5, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1192 : Fin 1 → Fin 1
s₆₅ₗ1192 = (λ { fzero → fzero })

--   叶 1193: 路径 (12, 5, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1193 : Fin 2 → Fin 1
s₆₅ₗ1193 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1194: 路径 (12, 5, 5), 选格 [1, 2], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1194 : Fin 2 → Fin 1
s₆₅ₗ1194 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1195: 路径 (12, 6, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1195 : Fin 3 → Fin 1
s₆₅ₗ1195 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1196: 路径 (12, 6, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1196 : Fin 3 → Fin 1
s₆₅ₗ1196 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1197: 路径 (12, 6, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1197 : Fin 3 → Fin 1
s₆₅ₗ1197 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1198: 路径 (12, 6, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1198 : Fin 3 → Fin 1
s₆₅ₗ1198 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1199: 路径 (12, 6, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1199 : Fin 1 → Fin 1
s₆₅ₗ1199 = (λ { fzero → fzero })

--   叶 1200: 路径 (12, 6, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1200 : Fin 1 → Fin 1
s₆₅ₗ1200 = (λ { fzero → fzero })

--   叶 1201: 路径 (12, 6, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1201 : Fin 3 → Fin 1
s₆₅ₗ1201 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1202: 路径 (12, 6, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1202 : Fin 3 → Fin 1
s₆₅ₗ1202 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1203: 路径 (12, 6, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1203 : Fin 3 → Fin 1
s₆₅ₗ1203 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1204: 路径 (12, 6, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1204 : Fin 3 → Fin 1
s₆₅ₗ1204 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1205: 路径 (12, 6, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1205 : Fin 1 → Fin 1
s₆₅ₗ1205 = (λ { fzero → fzero })

--   叶 1206: 路径 (12, 6, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1206 : Fin 1 → Fin 1
s₆₅ₗ1206 = (λ { fzero → fzero })

--   叶 1207: 路径 (12, 6, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1207 : Fin 2 → Fin 1
s₆₅ₗ1207 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1208: 路径 (12, 6, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1208 : Fin 3 → Fin 1
s₆₅ₗ1208 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1209: 路径 (12, 6, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1209 : Fin 3 → Fin 1
s₆₅ₗ1209 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1210: 路径 (12, 6, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1210 : Fin 3 → Fin 1
s₆₅ₗ1210 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1211: 路径 (12, 6, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1211 : Fin 3 → Fin 1
s₆₅ₗ1211 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1212: 路径 (12, 6, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1212 : Fin 1 → Fin 1
s₆₅ₗ1212 = (λ { fzero → fzero })

--   叶 1213: 路径 (12, 6, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1213 : Fin 1 → Fin 1
s₆₅ₗ1213 = (λ { fzero → fzero })

--   叶 1214: 路径 (12, 6, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1214 : Fin 3 → Fin 1
s₆₅ₗ1214 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1215: 路径 (12, 6, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1215 : Fin 3 → Fin 1
s₆₅ₗ1215 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1216: 路径 (12, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1216 : Fin 3 → Fin 1
s₆₅ₗ1216 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1217: 路径 (12, 6, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1217 : Fin 3 → Fin 1
s₆₅ₗ1217 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1218: 路径 (12, 6, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1218 : Fin 1 → Fin 1
s₆₅ₗ1218 = (λ { fzero → fzero })

--   叶 1219: 路径 (12, 6, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1219 : Fin 1 → Fin 1
s₆₅ₗ1219 = (λ { fzero → fzero })

--   叶 1220: 路径 (12, 6, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1220 : Fin 2 → Fin 1
s₆₅ₗ1220 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1221: 路径 (12, 6, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1221 : Fin 2 → Fin 1
s₆₅ₗ1221 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1222: 路径 (12, 6, 6), 选格 [1, 2], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1222 : Fin 2 → Fin 1
s₆₅ₗ1222 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1223: 路径 (12, 7, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1223 : Fin 3 → Fin 1
s₆₅ₗ1223 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1224: 路径 (12, 7, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1224 : Fin 3 → Fin 1
s₆₅ₗ1224 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1225: 路径 (12, 7, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1225 : Fin 3 → Fin 1
s₆₅ₗ1225 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1226: 路径 (12, 7, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1226 : Fin 3 → Fin 1
s₆₅ₗ1226 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1227: 路径 (12, 7, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1227 : Fin 1 → Fin 1
s₆₅ₗ1227 = (λ { fzero → fzero })

--   叶 1228: 路径 (12, 7, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1228 : Fin 1 → Fin 1
s₆₅ₗ1228 = (λ { fzero → fzero })

--   叶 1229: 路径 (12, 7, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1229 : Fin 3 → Fin 1
s₆₅ₗ1229 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1230: 路径 (12, 7, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1230 : Fin 3 → Fin 1
s₆₅ₗ1230 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1231: 路径 (12, 7, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1231 : Fin 3 → Fin 1
s₆₅ₗ1231 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1232: 路径 (12, 7, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1232 : Fin 3 → Fin 1
s₆₅ₗ1232 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1233: 路径 (12, 7, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1233 : Fin 1 → Fin 1
s₆₅ₗ1233 = (λ { fzero → fzero })

--   叶 1234: 路径 (12, 7, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1234 : Fin 1 → Fin 1
s₆₅ₗ1234 = (λ { fzero → fzero })

--   叶 1235: 路径 (12, 7, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1235 : Fin 2 → Fin 1
s₆₅ₗ1235 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1236: 路径 (12, 7, 5), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1236 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1236 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1236 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1236 c k) ⊗ (ω₆₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1236 fzero fzero = refl
orth₆₅ₗ1236 fzero (fsuc fzero) = refl
orth₆₅ₗ1236 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1236 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1236 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1236 = line-bound≡ B₆₅ A₆₅ₗ1236 9 refl

--   叶 1237: 路径 (12, 7, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1237 : Fin 3 → Fin 1
s₆₅ₗ1237 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1238: 路径 (12, 7, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1238 : Fin 3 → Fin 1
s₆₅ₗ1238 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1239: 路径 (12, 7, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1239 : Fin 3 → Fin 1
s₆₅ₗ1239 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1240: 路径 (12, 7, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1240 : Fin 3 → Fin 1
s₆₅ₗ1240 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1241: 路径 (12, 7, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1241 : Fin 1 → Fin 1
s₆₅ₗ1241 = (λ { fzero → fzero })

--   叶 1242: 路径 (12, 7, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1242 : Fin 1 → Fin 1
s₆₅ₗ1242 = (λ { fzero → fzero })

--   叶 1243: 路径 (12, 7, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1243 : Fin 3 → Fin 1
s₆₅ₗ1243 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1244: 路径 (12, 7, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1244 : Fin 3 → Fin 1
s₆₅ₗ1244 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1245: 路径 (12, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1245 : Fin 3 → Fin 1
s₆₅ₗ1245 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1246: 路径 (12, 7, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1246 : Fin 3 → Fin 1
s₆₅ₗ1246 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1247: 路径 (12, 7, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1247 : Fin 1 → Fin 1
s₆₅ₗ1247 = (λ { fzero → fzero })

--   叶 1248: 路径 (12, 7, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1248 : Fin 1 → Fin 1
s₆₅ₗ1248 = (λ { fzero → fzero })

--   叶 1249: 路径 (12, 7, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1249 : Fin 2 → Fin 1
s₆₅ₗ1249 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1250: 路径 (12, 7, 6, 5), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1250 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1250 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1250 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1250 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1250 fzero fzero = refl
orth₆₅ₗ1250 fzero (fsuc fzero) = refl
orth₆₅ₗ1250 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1250 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1250 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1250 = line-bound≡ B₆₅ A₆₅ₗ1250 9 refl

--   叶 1251: 路径 (12, 7, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1251 : Fin 2 → Fin 1
s₆₅ₗ1251 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1252: 路径 (12, 7, 7), 选格 [1, 2], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1252 : Fin 2 → Fin 1
s₆₅ₗ1252 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1253: 路径 (12, 8, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1253 : Fin 3 → Fin 1
s₆₅ₗ1253 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1254: 路径 (12, 8, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1254 : Fin 3 → Fin 1
s₆₅ₗ1254 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1255: 路径 (12, 8, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1255 : Fin 3 → Fin 1
s₆₅ₗ1255 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1256: 路径 (12, 8, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1256 : Fin 3 → Fin 1
s₆₅ₗ1256 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1257: 路径 (12, 8, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1257 : Fin 1 → Fin 1
s₆₅ₗ1257 = (λ { fzero → fzero })

--   叶 1258: 路径 (12, 8, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1258 : Fin 1 → Fin 1
s₆₅ₗ1258 = (λ { fzero → fzero })

--   叶 1259: 路径 (12, 8, 4), 选格 [0, 1, 2], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1259 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1259 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1259 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1259 c k) ⊗ (ω₆₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1259 fzero fzero = refl
orth₆₅ₗ1259 fzero (fsuc fzero) = refl
orth₆₅ₗ1259 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1259 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1259 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1259 = line-bound≡ B₆₅ A₆₅ₗ1259 9 refl

--   叶 1260: 路径 (12, 8, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1260 : Fin 3 → Fin 1
s₆₅ₗ1260 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1261: 路径 (12, 8, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1261 : Fin 3 → Fin 1
s₆₅ₗ1261 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1262: 路径 (12, 8, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1262 : Fin 3 → Fin 1
s₆₅ₗ1262 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1263: 路径 (12, 8, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1263 : Fin 3 → Fin 1
s₆₅ₗ1263 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1264: 路径 (12, 8, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1264 : Fin 1 → Fin 1
s₆₅ₗ1264 = (λ { fzero → fzero })

--   叶 1265: 路径 (12, 8, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1265 : Fin 1 → Fin 1
s₆₅ₗ1265 = (λ { fzero → fzero })

--   叶 1266: 路径 (12, 8, 5, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1266 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1266 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1266 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1266 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1266 fzero fzero = refl
orth₆₅ₗ1266 fzero (fsuc fzero) = refl
orth₆₅ₗ1266 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1266 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1266 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1266 = line-bound≡ B₆₅ A₆₅ₗ1266 9 refl

--   叶 1267: 路径 (12, 8, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1267 : Fin 2 → Fin 1
s₆₅ₗ1267 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1268: 路径 (12, 8, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1268 : Fin 3 → Fin 1
s₆₅ₗ1268 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1269: 路径 (12, 8, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1269 : Fin 3 → Fin 1
s₆₅ₗ1269 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1270: 路径 (12, 8, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1270 : Fin 3 → Fin 1
s₆₅ₗ1270 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1271: 路径 (12, 8, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1271 : Fin 3 → Fin 1
s₆₅ₗ1271 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1272: 路径 (12, 8, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1272 : Fin 1 → Fin 1
s₆₅ₗ1272 = (λ { fzero → fzero })

--   叶 1273: 路径 (12, 8, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1273 : Fin 1 → Fin 1
s₆₅ₗ1273 = (λ { fzero → fzero })

--   叶 1274: 路径 (12, 8, 6, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1274 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1274 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1274 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1274 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1274 fzero fzero = refl
orth₆₅ₗ1274 fzero (fsuc fzero) = refl
orth₆₅ₗ1274 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1274 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1274 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1274 = line-bound≡ B₆₅ A₆₅ₗ1274 9 refl

--   叶 1275: 路径 (12, 8, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1275 : Fin 3 → Fin 1
s₆₅ₗ1275 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1276: 路径 (12, 8, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1276 : Fin 3 → Fin 1
s₆₅ₗ1276 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1277: 路径 (12, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1277 : Fin 3 → Fin 1
s₆₅ₗ1277 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1278: 路径 (12, 8, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1278 : Fin 3 → Fin 1
s₆₅ₗ1278 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1279: 路径 (12, 8, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1279 : Fin 1 → Fin 1
s₆₅ₗ1279 = (λ { fzero → fzero })

--   叶 1280: 路径 (12, 8, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1280 : Fin 1 → Fin 1
s₆₅ₗ1280 = (λ { fzero → fzero })

--   叶 1281: 路径 (12, 8, 6, 5, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1281 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1281 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1281 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1281 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1281 fzero fzero = refl
orth₆₅ₗ1281 fzero (fsuc fzero) = refl
orth₆₅ₗ1281 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1281 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1281 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1281 = line-bound≡ B₆₅ A₆₅ₗ1281 9 refl

--   叶 1282: 路径 (12, 8, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1282 : Fin 2 → Fin 1
s₆₅ₗ1282 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1283: 路径 (12, 8, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1283 : Fin 2 → Fin 1
s₆₅ₗ1283 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1284: 路径 (12, 8, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1284 : Fin 3 → Fin 1
s₆₅ₗ1284 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1285: 路径 (12, 8, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1285 : Fin 3 → Fin 1
s₆₅ₗ1285 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1286: 路径 (12, 8, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1286 : Fin 3 → Fin 1
s₆₅ₗ1286 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1287: 路径 (12, 8, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1287 : Fin 3 → Fin 1
s₆₅ₗ1287 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1288: 路径 (12, 8, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1288 : Fin 1 → Fin 1
s₆₅ₗ1288 = (λ { fzero → fzero })

--   叶 1289: 路径 (12, 8, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1289 : Fin 1 → Fin 1
s₆₅ₗ1289 = (λ { fzero → fzero })

--   叶 1290: 路径 (12, 8, 7, 4), 选格 [0, 1, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1290 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1290 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1290 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1290 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1290 fzero fzero = refl
orth₆₅ₗ1290 fzero (fsuc fzero) = refl
orth₆₅ₗ1290 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1290 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1290 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1290 = line-bound≡ B₆₅ A₆₅ₗ1290 9 refl

--   叶 1291: 路径 (12, 8, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1291 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1291 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1291 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1291 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1291 fzero fzero = refl
orth₆₅ₗ1291 fzero (fsuc fzero) = refl
orth₆₅ₗ1291 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1291 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1291 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1291 = line-bound≡ B₆₅ A₆₅ₗ1291 9 refl

--   叶 1292: 路径 (12, 8, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1292 : Fin 3 → Fin 1
s₆₅ₗ1292 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1293: 路径 (12, 8, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1293 : Fin 3 → Fin 1
s₆₅ₗ1293 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1294: 路径 (12, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1294 : Fin 3 → Fin 1
s₆₅ₗ1294 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1295: 路径 (12, 8, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1295 : Fin 3 → Fin 1
s₆₅ₗ1295 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1296: 路径 (12, 8, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1296 : Fin 1 → Fin 1
s₆₅ₗ1296 = (λ { fzero → fzero })

--   叶 1297: 路径 (12, 8, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1297 : Fin 1 → Fin 1
s₆₅ₗ1297 = (λ { fzero → fzero })

--   叶 1298: 路径 (12, 8, 7, 6, 4), 选格 [0, 1, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1298 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1298 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1298 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1298 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1298 fzero fzero = refl
orth₆₅ₗ1298 fzero (fsuc fzero) = refl
orth₆₅ₗ1298 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1298 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1298 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1298 = line-bound≡ B₆₅ A₆₅ₗ1298 9 refl

--   叶 1299: 路径 (12, 8, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1299 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1299 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1299 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1299 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1299 fzero fzero = refl
orth₆₅ₗ1299 fzero (fsuc fzero) = refl
orth₆₅ₗ1299 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1299 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1299 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1299 = line-bound≡ B₆₅ A₆₅ₗ1299 9 refl

--   叶 1300: 路径 (12, 8, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1300 : Fin 2 → Fin 1
s₆₅ₗ1300 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1301: 路径 (12, 8, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1301 : Fin 2 → Fin 1
s₆₅ₗ1301 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1302: 路径 (12, 8, 8), 选格 [1, 2], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1302 : Fin 2 → Fin 1
s₆₅ₗ1302 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1303: 路径 (12, 9, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1303 : Fin 3 → Fin 1
s₆₅ₗ1303 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1304: 路径 (12, 9, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1304 : Fin 3 → Fin 1
s₆₅ₗ1304 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1305: 路径 (12, 9, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1305 : Fin 3 → Fin 1
s₆₅ₗ1305 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1306: 路径 (12, 9, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1306 : Fin 3 → Fin 1
s₆₅ₗ1306 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1307: 路径 (12, 9, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1307 : Fin 1 → Fin 1
s₆₅ₗ1307 = (λ { fzero → fzero })

--   叶 1308: 路径 (12, 9, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1308 : Fin 1 → Fin 1
s₆₅ₗ1308 = (λ { fzero → fzero })

--   叶 1309: 路径 (12, 9, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1309 : Fin 3 → Fin 1
s₆₅ₗ1309 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1310: 路径 (12, 9, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1310 : Fin 3 → Fin 1
s₆₅ₗ1310 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1311: 路径 (12, 9, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1311 : Fin 3 → Fin 1
s₆₅ₗ1311 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1312: 路径 (12, 9, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1312 : Fin 3 → Fin 1
s₆₅ₗ1312 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1313: 路径 (12, 9, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1313 : Fin 1 → Fin 1
s₆₅ₗ1313 = (λ { fzero → fzero })

--   叶 1314: 路径 (12, 9, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1314 : Fin 1 → Fin 1
s₆₅ₗ1314 = (λ { fzero → fzero })

--   叶 1315: 路径 (12, 9, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1315 : Fin 2 → Fin 1
s₆₅ₗ1315 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1316: 路径 (12, 9, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1316 : Fin 3 → Fin 1
s₆₅ₗ1316 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1317: 路径 (12, 9, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1317 : Fin 3 → Fin 1
s₆₅ₗ1317 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1318: 路径 (12, 9, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1318 : Fin 3 → Fin 1
s₆₅ₗ1318 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1319: 路径 (12, 9, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1319 : Fin 3 → Fin 1
s₆₅ₗ1319 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1320: 路径 (12, 9, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1320 : Fin 1 → Fin 1
s₆₅ₗ1320 = (λ { fzero → fzero })

--   叶 1321: 路径 (12, 9, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1321 : Fin 1 → Fin 1
s₆₅ₗ1321 = (λ { fzero → fzero })

--   叶 1322: 路径 (12, 9, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1322 : Fin 3 → Fin 1
s₆₅ₗ1322 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1323: 路径 (12, 9, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1323 : Fin 3 → Fin 1
s₆₅ₗ1323 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1324: 路径 (12, 9, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1324 : Fin 3 → Fin 1
s₆₅ₗ1324 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1325: 路径 (12, 9, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1325 : Fin 3 → Fin 1
s₆₅ₗ1325 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1326: 路径 (12, 9, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1326 : Fin 1 → Fin 1
s₆₅ₗ1326 = (λ { fzero → fzero })

--   叶 1327: 路径 (12, 9, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1327 : Fin 1 → Fin 1
s₆₅ₗ1327 = (λ { fzero → fzero })

--   叶 1328: 路径 (12, 9, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1328 : Fin 2 → Fin 1
s₆₅ₗ1328 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1329: 路径 (12, 9, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1329 : Fin 2 → Fin 1
s₆₅ₗ1329 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1330: 路径 (12, 9, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1330 : Fin 3 → Fin 1
s₆₅ₗ1330 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1331: 路径 (12, 9, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1331 : Fin 3 → Fin 1
s₆₅ₗ1331 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1332: 路径 (12, 9, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1332 : Fin 3 → Fin 1
s₆₅ₗ1332 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1333: 路径 (12, 9, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1333 : Fin 3 → Fin 1
s₆₅ₗ1333 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1334: 路径 (12, 9, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1334 : Fin 1 → Fin 1
s₆₅ₗ1334 = (λ { fzero → fzero })

--   叶 1335: 路径 (12, 9, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1335 : Fin 1 → Fin 1
s₆₅ₗ1335 = (λ { fzero → fzero })

--   叶 1336: 路径 (12, 9, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1336 : Fin 3 → Fin 1
s₆₅ₗ1336 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1337: 路径 (12, 9, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1337 : Fin 3 → Fin 1
s₆₅ₗ1337 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1338: 路径 (12, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1338 : Fin 3 → Fin 1
s₆₅ₗ1338 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1339: 路径 (12, 9, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1339 : Fin 3 → Fin 1
s₆₅ₗ1339 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1340: 路径 (12, 9, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1340 : Fin 1 → Fin 1
s₆₅ₗ1340 = (λ { fzero → fzero })

--   叶 1341: 路径 (12, 9, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1341 : Fin 1 → Fin 1
s₆₅ₗ1341 = (λ { fzero → fzero })

--   叶 1342: 路径 (12, 9, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1342 : Fin 2 → Fin 1
s₆₅ₗ1342 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1343: 路径 (12, 9, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1343 : Fin 3 → Fin 1
s₆₅ₗ1343 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1344: 路径 (12, 9, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1344 : Fin 3 → Fin 1
s₆₅ₗ1344 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1345: 路径 (12, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1345 : Fin 3 → Fin 1
s₆₅ₗ1345 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1346: 路径 (12, 9, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1346 : Fin 3 → Fin 1
s₆₅ₗ1346 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1347: 路径 (12, 9, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1347 : Fin 1 → Fin 1
s₆₅ₗ1347 = (λ { fzero → fzero })

--   叶 1348: 路径 (12, 9, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1348 : Fin 1 → Fin 1
s₆₅ₗ1348 = (λ { fzero → fzero })

--   叶 1349: 路径 (12, 9, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1349 : Fin 3 → Fin 1
s₆₅ₗ1349 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1350: 路径 (12, 9, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1350 : Fin 3 → Fin 1
s₆₅ₗ1350 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1351: 路径 (12, 9, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1351 : Fin 3 → Fin 1
s₆₅ₗ1351 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1352: 路径 (12, 9, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1352 : Fin 3 → Fin 1
s₆₅ₗ1352 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1353: 路径 (12, 9, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1353 : Fin 1 → Fin 1
s₆₅ₗ1353 = (λ { fzero → fzero })

--   叶 1354: 路径 (12, 9, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1354 : Fin 1 → Fin 1
s₆₅ₗ1354 = (λ { fzero → fzero })

--   叶 1355: 路径 (12, 9, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1355 : Fin 2 → Fin 1
s₆₅ₗ1355 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1356: 路径 (12, 9, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1356 : Fin 2 → Fin 1
s₆₅ₗ1356 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1357: 路径 (12, 9, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1357 : Fin 2 → Fin 1
s₆₅ₗ1357 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1358: 路径 (12, 9, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1358 : Fin 3 → Fin 1
s₆₅ₗ1358 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1359: 路径 (12, 9, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1359 : Fin 3 → Fin 1
s₆₅ₗ1359 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1360: 路径 (12, 9, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1360 : Fin 3 → Fin 1
s₆₅ₗ1360 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1361: 路径 (12, 9, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1361 : Fin 3 → Fin 1
s₆₅ₗ1361 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1362: 路径 (12, 9, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1362 : Fin 1 → Fin 1
s₆₅ₗ1362 = (λ { fzero → fzero })

--   叶 1363: 路径 (12, 9, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1363 : Fin 1 → Fin 1
s₆₅ₗ1363 = (λ { fzero → fzero })

--   叶 1364: 路径 (12, 9, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1364 : Fin 3 → Fin 1
s₆₅ₗ1364 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1365: 路径 (12, 9, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1365 : Fin 3 → Fin 1
s₆₅ₗ1365 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1366: 路径 (12, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1366 : Fin 3 → Fin 1
s₆₅ₗ1366 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1367: 路径 (12, 9, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1367 : Fin 3 → Fin 1
s₆₅ₗ1367 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1368: 路径 (12, 9, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1368 : Fin 1 → Fin 1
s₆₅ₗ1368 = (λ { fzero → fzero })

--   叶 1369: 路径 (12, 9, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1369 : Fin 1 → Fin 1
s₆₅ₗ1369 = (λ { fzero → fzero })

--   叶 1370: 路径 (12, 9, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1370 : Fin 2 → Fin 1
s₆₅ₗ1370 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1371: 路径 (12, 9, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1371 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1371 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1371 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1371 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1371 fzero fzero = refl
orth₆₅ₗ1371 fzero (fsuc fzero) = refl
orth₆₅ₗ1371 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1371 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1371 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1371 = line-bound≡ B₆₅ A₆₅ₗ1371 9 refl

--   叶 1372: 路径 (12, 9, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1372 : Fin 3 → Fin 1
s₆₅ₗ1372 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1373: 路径 (12, 9, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1373 : Fin 3 → Fin 1
s₆₅ₗ1373 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1374: 路径 (12, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1374 : Fin 3 → Fin 1
s₆₅ₗ1374 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1375: 路径 (12, 9, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1375 : Fin 3 → Fin 1
s₆₅ₗ1375 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1376: 路径 (12, 9, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1376 : Fin 1 → Fin 1
s₆₅ₗ1376 = (λ { fzero → fzero })

--   叶 1377: 路径 (12, 9, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1377 : Fin 1 → Fin 1
s₆₅ₗ1377 = (λ { fzero → fzero })

--   叶 1378: 路径 (12, 9, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1378 : Fin 3 → Fin 1
s₆₅ₗ1378 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1379: 路径 (12, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1379 : Fin 3 → Fin 1
s₆₅ₗ1379 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1380: 路径 (12, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1380 : Fin 3 → Fin 1
s₆₅ₗ1380 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1381: 路径 (12, 9, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1381 : Fin 3 → Fin 1
s₆₅ₗ1381 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1382: 路径 (12, 9, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1382 : Fin 1 → Fin 1
s₆₅ₗ1382 = (λ { fzero → fzero })

--   叶 1383: 路径 (12, 9, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1383 : Fin 1 → Fin 1
s₆₅ₗ1383 = (λ { fzero → fzero })

--   叶 1384: 路径 (12, 9, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1384 : Fin 2 → Fin 1
s₆₅ₗ1384 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1385: 路径 (12, 9, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1385 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1385 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1385 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1385 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1385 fzero fzero = refl
orth₆₅ₗ1385 fzero (fsuc fzero) = refl
orth₆₅ₗ1385 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1385 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1385 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1385 = line-bound≡ B₆₅ A₆₅ₗ1385 9 refl

--   叶 1386: 路径 (12, 9, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1386 : Fin 2 → Fin 1
s₆₅ₗ1386 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1387: 路径 (12, 9, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1387 : Fin 2 → Fin 1
s₆₅ₗ1387 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1388: 路径 (12, 9, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1388 : Fin 3 → Fin 1
s₆₅ₗ1388 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1389: 路径 (12, 9, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1389 : Fin 3 → Fin 1
s₆₅ₗ1389 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1390: 路径 (12, 9, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1390 : Fin 3 → Fin 1
s₆₅ₗ1390 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1391: 路径 (12, 9, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1391 : Fin 3 → Fin 1
s₆₅ₗ1391 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1392: 路径 (12, 9, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1392 : Fin 1 → Fin 1
s₆₅ₗ1392 = (λ { fzero → fzero })

--   叶 1393: 路径 (12, 9, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1393 : Fin 1 → Fin 1
s₆₅ₗ1393 = (λ { fzero → fzero })

--   叶 1394: 路径 (12, 9, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1394 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1394 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1394 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1394 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1394 fzero fzero = refl
orth₆₅ₗ1394 fzero (fsuc fzero) = refl
orth₆₅ₗ1394 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1394 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1394 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1394 = line-bound≡ B₆₅ A₆₅ₗ1394 9 refl

--   叶 1395: 路径 (12, 9, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1395 : Fin 3 → Fin 1
s₆₅ₗ1395 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1396: 路径 (12, 9, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1396 : Fin 3 → Fin 1
s₆₅ₗ1396 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1397: 路径 (12, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1397 : Fin 3 → Fin 1
s₆₅ₗ1397 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1398: 路径 (12, 9, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1398 : Fin 3 → Fin 1
s₆₅ₗ1398 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1399: 路径 (12, 9, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1399 : Fin 1 → Fin 1
s₆₅ₗ1399 = (λ { fzero → fzero })

--   叶 1400: 路径 (12, 9, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1400 : Fin 1 → Fin 1
s₆₅ₗ1400 = (λ { fzero → fzero })

--   叶 1401: 路径 (12, 9, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1401 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1401 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1401 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1401 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1401 fzero fzero = refl
orth₆₅ₗ1401 fzero (fsuc fzero) = refl
orth₆₅ₗ1401 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1401 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1401 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1401 = line-bound≡ B₆₅ A₆₅ₗ1401 9 refl

--   叶 1402: 路径 (12, 9, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1402 : Fin 2 → Fin 1
s₆₅ₗ1402 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1403: 路径 (12, 9, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1403 : Fin 3 → Fin 1
s₆₅ₗ1403 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1404: 路径 (12, 9, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1404 : Fin 3 → Fin 1
s₆₅ₗ1404 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1405: 路径 (12, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1405 : Fin 3 → Fin 1
s₆₅ₗ1405 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1406: 路径 (12, 9, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1406 : Fin 3 → Fin 1
s₆₅ₗ1406 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1407: 路径 (12, 9, 8, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1407 : Fin 1 → Fin 1
s₆₅ₗ1407 = (λ { fzero → fzero })

--   叶 1408: 路径 (12, 9, 8, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1408 : Fin 1 → Fin 1
s₆₅ₗ1408 = (λ { fzero → fzero })

--   叶 1409: 路径 (12, 9, 8, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1409 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1409 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1409 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1409 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1409 fzero fzero = refl
orth₆₅ₗ1409 fzero (fsuc fzero) = refl
orth₆₅ₗ1409 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1409 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1409 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1409 = line-bound≡ B₆₅ A₆₅ₗ1409 9 refl

--   叶 1410: 路径 (12, 9, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1410 : Fin 3 → Fin 1
s₆₅ₗ1410 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1411: 路径 (12, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1411 : Fin 3 → Fin 1
s₆₅ₗ1411 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1412: 路径 (12, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1412 : Fin 3 → Fin 1
s₆₅ₗ1412 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1413: 路径 (12, 9, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1413 : Fin 3 → Fin 1
s₆₅ₗ1413 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1414: 路径 (12, 9, 8, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1414 : Fin 1 → Fin 1
s₆₅ₗ1414 = (λ { fzero → fzero })

--   叶 1415: 路径 (12, 9, 8, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1415 : Fin 1 → Fin 1
s₆₅ₗ1415 = (λ { fzero → fzero })

--   叶 1416: 路径 (12, 9, 8, 6, 5, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1416 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1416 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1416 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1416 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1416 fzero fzero = refl
orth₆₅ₗ1416 fzero (fsuc fzero) = refl
orth₆₅ₗ1416 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1416 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1416 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1416 = line-bound≡ B₆₅ A₆₅ₗ1416 9 refl

--   叶 1417: 路径 (12, 9, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1417 : Fin 2 → Fin 1
s₆₅ₗ1417 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1418: 路径 (12, 9, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1418 : Fin 2 → Fin 1
s₆₅ₗ1418 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1419: 路径 (12, 9, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1419 : Fin 3 → Fin 1
s₆₅ₗ1419 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1420: 路径 (12, 9, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1420 : Fin 3 → Fin 1
s₆₅ₗ1420 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1421: 路径 (12, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1421 : Fin 3 → Fin 1
s₆₅ₗ1421 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1422: 路径 (12, 9, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1422 : Fin 3 → Fin 1
s₆₅ₗ1422 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1423: 路径 (12, 9, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1423 : Fin 1 → Fin 1
s₆₅ₗ1423 = (λ { fzero → fzero })

--   叶 1424: 路径 (12, 9, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1424 : Fin 1 → Fin 1
s₆₅ₗ1424 = (λ { fzero → fzero })

--   叶 1425: 路径 (12, 9, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1425 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1425 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1425 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1425 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1425 fzero fzero = refl
orth₆₅ₗ1425 fzero (fsuc fzero) = refl
orth₆₅ₗ1425 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1425 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1425 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1425 = line-bound≡ B₆₅ A₆₅ₗ1425 9 refl

--   叶 1426: 路径 (12, 9, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1426 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1426 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1426 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1426 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1426 fzero fzero = refl
orth₆₅ₗ1426 fzero (fsuc fzero) = refl
orth₆₅ₗ1426 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1426 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1426 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1426 = line-bound≡ B₆₅ A₆₅ₗ1426 9 refl

--   叶 1427: 路径 (12, 9, 8, 7, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1427 : Fin 3 → Fin 1
s₆₅ₗ1427 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1428: 路径 (12, 9, 8, 7, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1428 : Fin 3 → Fin 1
s₆₅ₗ1428 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1429: 路径 (12, 9, 8, 7, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1429 : Fin 3 → Fin 1
s₆₅ₗ1429 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1430: 路径 (12, 9, 8, 7, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1430 : Fin 3 → Fin 1
s₆₅ₗ1430 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1431: 路径 (12, 9, 8, 7, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1431 : Fin 1 → Fin 1
s₆₅ₗ1431 = (λ { fzero → fzero })

--   叶 1432: 路径 (12, 9, 8, 7, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1432 : Fin 1 → Fin 1
s₆₅ₗ1432 = (λ { fzero → fzero })

--   叶 1433: 路径 (12, 9, 8, 7, 6, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1433 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1433 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1433 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1433 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1433 fzero fzero = refl
orth₆₅ₗ1433 fzero (fsuc fzero) = refl
orth₆₅ₗ1433 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1433 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1433 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1433 = line-bound≡ B₆₅ A₆₅ₗ1433 9 refl

--   叶 1434: 路径 (12, 9, 8, 7, 6, 5), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1434 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1434 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1434 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1434 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1434 fzero fzero = refl
orth₆₅ₗ1434 fzero (fsuc fzero) = refl
orth₆₅ₗ1434 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1434 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1434 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1434 = line-bound≡ B₆₅ A₆₅ₗ1434 9 refl

--   叶 1435: 路径 (12, 9, 8, 7, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1435 : Fin 2 → Fin 1
s₆₅ₗ1435 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1436: 路径 (12, 9, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1436 : Fin 2 → Fin 1
s₆₅ₗ1436 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1437: 路径 (12, 9, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1437 : Fin 2 → Fin 1
s₆₅ₗ1437 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1438: 路径 (12, 9, 9), 选格 [1, 2], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1438 : Fin 2 → Fin 1
s₆₅ₗ1438 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1439: 路径 (12, 10, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1439 : Fin 3 → Fin 1
s₆₅ₗ1439 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1440: 路径 (12, 10, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1440 : Fin 3 → Fin 1
s₆₅ₗ1440 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1441: 路径 (12, 10, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1441 : Fin 3 → Fin 1
s₆₅ₗ1441 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1442: 路径 (12, 10, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1442 : Fin 3 → Fin 1
s₆₅ₗ1442 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1443: 路径 (12, 10, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1443 : Fin 1 → Fin 1
s₆₅ₗ1443 = (λ { fzero → fzero })

--   叶 1444: 路径 (12, 10, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1444 : Fin 1 → Fin 1
s₆₅ₗ1444 = (λ { fzero → fzero })

--   叶 1445: 路径 (12, 10, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1445 : Fin 3 → Fin 1
s₆₅ₗ1445 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1446: 路径 (12, 10, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1446 : Fin 3 → Fin 1
s₆₅ₗ1446 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1447: 路径 (12, 10, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1447 : Fin 3 → Fin 1
s₆₅ₗ1447 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1448: 路径 (12, 10, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1448 : Fin 3 → Fin 1
s₆₅ₗ1448 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1449: 路径 (12, 10, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1449 : Fin 1 → Fin 1
s₆₅ₗ1449 = (λ { fzero → fzero })

--   叶 1450: 路径 (12, 10, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1450 : Fin 1 → Fin 1
s₆₅ₗ1450 = (λ { fzero → fzero })

--   叶 1451: 路径 (12, 10, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1451 : Fin 2 → Fin 1
s₆₅ₗ1451 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1452: 路径 (12, 10, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1452 : Fin 3 → Fin 1
s₆₅ₗ1452 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1453: 路径 (12, 10, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1453 : Fin 3 → Fin 1
s₆₅ₗ1453 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1454: 路径 (12, 10, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1454 : Fin 3 → Fin 1
s₆₅ₗ1454 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1455: 路径 (12, 10, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1455 : Fin 3 → Fin 1
s₆₅ₗ1455 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1456: 路径 (12, 10, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1456 : Fin 1 → Fin 1
s₆₅ₗ1456 = (λ { fzero → fzero })

--   叶 1457: 路径 (12, 10, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1457 : Fin 1 → Fin 1
s₆₅ₗ1457 = (λ { fzero → fzero })

--   叶 1458: 路径 (12, 10, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1458 : Fin 3 → Fin 1
s₆₅ₗ1458 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1459: 路径 (12, 10, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1459 : Fin 3 → Fin 1
s₆₅ₗ1459 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1460: 路径 (12, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1460 : Fin 3 → Fin 1
s₆₅ₗ1460 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1461: 路径 (12, 10, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1461 : Fin 3 → Fin 1
s₆₅ₗ1461 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1462: 路径 (12, 10, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1462 : Fin 1 → Fin 1
s₆₅ₗ1462 = (λ { fzero → fzero })

--   叶 1463: 路径 (12, 10, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1463 : Fin 1 → Fin 1
s₆₅ₗ1463 = (λ { fzero → fzero })

--   叶 1464: 路径 (12, 10, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1464 : Fin 2 → Fin 1
s₆₅ₗ1464 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1465: 路径 (12, 10, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1465 : Fin 2 → Fin 1
s₆₅ₗ1465 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1466: 路径 (12, 10, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1466 : Fin 3 → Fin 1
s₆₅ₗ1466 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1467: 路径 (12, 10, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1467 : Fin 3 → Fin 1
s₆₅ₗ1467 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1468: 路径 (12, 10, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1468 : Fin 3 → Fin 1
s₆₅ₗ1468 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1469: 路径 (12, 10, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1469 : Fin 3 → Fin 1
s₆₅ₗ1469 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1470: 路径 (12, 10, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1470 : Fin 1 → Fin 1
s₆₅ₗ1470 = (λ { fzero → fzero })

--   叶 1471: 路径 (12, 10, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1471 : Fin 1 → Fin 1
s₆₅ₗ1471 = (λ { fzero → fzero })

--   叶 1472: 路径 (12, 10, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1472 : Fin 3 → Fin 1
s₆₅ₗ1472 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1473: 路径 (12, 10, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1473 : Fin 3 → Fin 1
s₆₅ₗ1473 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1474: 路径 (12, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1474 : Fin 3 → Fin 1
s₆₅ₗ1474 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1475: 路径 (12, 10, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1475 : Fin 3 → Fin 1
s₆₅ₗ1475 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1476: 路径 (12, 10, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1476 : Fin 1 → Fin 1
s₆₅ₗ1476 = (λ { fzero → fzero })

--   叶 1477: 路径 (12, 10, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1477 : Fin 1 → Fin 1
s₆₅ₗ1477 = (λ { fzero → fzero })

--   叶 1478: 路径 (12, 10, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1478 : Fin 2 → Fin 1
s₆₅ₗ1478 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1479: 路径 (12, 10, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1479 : Fin 3 → Fin 1
s₆₅ₗ1479 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1480: 路径 (12, 10, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1480 : Fin 3 → Fin 1
s₆₅ₗ1480 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1481: 路径 (12, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1481 : Fin 3 → Fin 1
s₆₅ₗ1481 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1482: 路径 (12, 10, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1482 : Fin 3 → Fin 1
s₆₅ₗ1482 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1483: 路径 (12, 10, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1483 : Fin 1 → Fin 1
s₆₅ₗ1483 = (λ { fzero → fzero })

--   叶 1484: 路径 (12, 10, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1484 : Fin 1 → Fin 1
s₆₅ₗ1484 = (λ { fzero → fzero })

--   叶 1485: 路径 (12, 10, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1485 : Fin 3 → Fin 1
s₆₅ₗ1485 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1486: 路径 (12, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1486 : Fin 3 → Fin 1
s₆₅ₗ1486 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1487: 路径 (12, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1487 : Fin 3 → Fin 1
s₆₅ₗ1487 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1488: 路径 (12, 10, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1488 : Fin 3 → Fin 1
s₆₅ₗ1488 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1489: 路径 (12, 10, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1489 : Fin 1 → Fin 1
s₆₅ₗ1489 = (λ { fzero → fzero })

--   叶 1490: 路径 (12, 10, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1490 : Fin 1 → Fin 1
s₆₅ₗ1490 = (λ { fzero → fzero })

--   叶 1491: 路径 (12, 10, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1491 : Fin 2 → Fin 1
s₆₅ₗ1491 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1492: 路径 (12, 10, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1492 : Fin 2 → Fin 1
s₆₅ₗ1492 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1493: 路径 (12, 10, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1493 : Fin 2 → Fin 1
s₆₅ₗ1493 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1494: 路径 (12, 10, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1494 : Fin 3 → Fin 1
s₆₅ₗ1494 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1495: 路径 (12, 10, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1495 : Fin 3 → Fin 1
s₆₅ₗ1495 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1496: 路径 (12, 10, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1496 : Fin 3 → Fin 1
s₆₅ₗ1496 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1497: 路径 (12, 10, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1497 : Fin 3 → Fin 1
s₆₅ₗ1497 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1498: 路径 (12, 10, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1498 : Fin 1 → Fin 1
s₆₅ₗ1498 = (λ { fzero → fzero })

--   叶 1499: 路径 (12, 10, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1499 : Fin 1 → Fin 1
s₆₅ₗ1499 = (λ { fzero → fzero })

--   叶 1500: 路径 (12, 10, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1500 : Fin 3 → Fin 1
s₆₅ₗ1500 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1501: 路径 (12, 10, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1501 : Fin 3 → Fin 1
s₆₅ₗ1501 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1502: 路径 (12, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1502 : Fin 3 → Fin 1
s₆₅ₗ1502 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1503: 路径 (12, 10, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1503 : Fin 3 → Fin 1
s₆₅ₗ1503 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1504: 路径 (12, 10, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1504 : Fin 1 → Fin 1
s₆₅ₗ1504 = (λ { fzero → fzero })

--   叶 1505: 路径 (12, 10, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1505 : Fin 1 → Fin 1
s₆₅ₗ1505 = (λ { fzero → fzero })

--   叶 1506: 路径 (12, 10, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1506 : Fin 2 → Fin 1
s₆₅ₗ1506 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1507: 路径 (12, 10, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1507 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1507 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1507 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1507 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1507 fzero fzero = refl
orth₆₅ₗ1507 fzero (fsuc fzero) = refl
orth₆₅ₗ1507 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1507 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1507 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1507 = line-bound≡ B₆₅ A₆₅ₗ1507 9 refl

--   叶 1508: 路径 (12, 10, 7, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1508 : Fin 3 → Fin 1
s₆₅ₗ1508 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1509: 路径 (12, 10, 7, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1509 : Fin 3 → Fin 1
s₆₅ₗ1509 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1510: 路径 (12, 10, 7, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1510 : Fin 3 → Fin 1
s₆₅ₗ1510 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1511: 路径 (12, 10, 7, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1511 : Fin 3 → Fin 1
s₆₅ₗ1511 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1512: 路径 (12, 10, 7, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1512 : Fin 1 → Fin 1
s₆₅ₗ1512 = (λ { fzero → fzero })

--   叶 1513: 路径 (12, 10, 7, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1513 : Fin 1 → Fin 1
s₆₅ₗ1513 = (λ { fzero → fzero })

--   叶 1514: 路径 (12, 10, 7, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1514 : Fin 3 → Fin 1
s₆₅ₗ1514 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1515: 路径 (12, 10, 7, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1515 : Fin 3 → Fin 1
s₆₅ₗ1515 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1516: 路径 (12, 10, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1516 : Fin 3 → Fin 1
s₆₅ₗ1516 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1517: 路径 (12, 10, 7, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1517 : Fin 3 → Fin 1
s₆₅ₗ1517 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1518: 路径 (12, 10, 7, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1518 : Fin 1 → Fin 1
s₆₅ₗ1518 = (λ { fzero → fzero })

--   叶 1519: 路径 (12, 10, 7, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1519 : Fin 1 → Fin 1
s₆₅ₗ1519 = (λ { fzero → fzero })

--   叶 1520: 路径 (12, 10, 7, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1520 : Fin 2 → Fin 1
s₆₅ₗ1520 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1521: 路径 (12, 10, 7, 6, 5), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1521 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1521 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1521 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1521 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1521 fzero fzero = refl
orth₆₅ₗ1521 fzero (fsuc fzero) = refl
orth₆₅ₗ1521 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1521 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1521 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1521 = line-bound≡ B₆₅ A₆₅ₗ1521 9 refl

--   叶 1522: 路径 (12, 10, 7, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1522 : Fin 2 → Fin 1
s₆₅ₗ1522 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1523: 路径 (12, 10, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1523 : Fin 2 → Fin 1
s₆₅ₗ1523 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1524: 路径 (12, 10, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1524 : Fin 3 → Fin 1
s₆₅ₗ1524 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1525: 路径 (12, 10, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1525 : Fin 3 → Fin 1
s₆₅ₗ1525 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1526: 路径 (12, 10, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1526 : Fin 3 → Fin 1
s₆₅ₗ1526 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1527: 路径 (12, 10, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1527 : Fin 3 → Fin 1
s₆₅ₗ1527 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1528: 路径 (12, 10, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1528 : Fin 1 → Fin 1
s₆₅ₗ1528 = (λ { fzero → fzero })

--   叶 1529: 路径 (12, 10, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1529 : Fin 1 → Fin 1
s₆₅ₗ1529 = (λ { fzero → fzero })

--   叶 1530: 路径 (12, 10, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1530 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1530 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1530 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1530 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1530 fzero fzero = refl
orth₆₅ₗ1530 fzero (fsuc fzero) = refl
orth₆₅ₗ1530 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1530 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1530 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1530 = line-bound≡ B₆₅ A₆₅ₗ1530 9 refl

--   叶 1531: 路径 (12, 10, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1531 : Fin 3 → Fin 1
s₆₅ₗ1531 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1532: 路径 (12, 10, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1532 : Fin 3 → Fin 1
s₆₅ₗ1532 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1533: 路径 (12, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1533 : Fin 3 → Fin 1
s₆₅ₗ1533 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1534: 路径 (12, 10, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1534 : Fin 3 → Fin 1
s₆₅ₗ1534 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1535: 路径 (12, 10, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1535 : Fin 1 → Fin 1
s₆₅ₗ1535 = (λ { fzero → fzero })

--   叶 1536: 路径 (12, 10, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1536 : Fin 1 → Fin 1
s₆₅ₗ1536 = (λ { fzero → fzero })

--   叶 1537: 路径 (12, 10, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1537 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1537 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1537 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1537 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1537 fzero fzero = refl
orth₆₅ₗ1537 fzero (fsuc fzero) = refl
orth₆₅ₗ1537 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1537 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1537 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1537 = line-bound≡ B₆₅ A₆₅ₗ1537 9 refl

--   叶 1538: 路径 (12, 10, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1538 : Fin 2 → Fin 1
s₆₅ₗ1538 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1539: 路径 (12, 10, 8, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1539 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1539 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ1539 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1539 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1539 fzero fzero = refl
orth₆₅ₗ1539 fzero (fsuc fzero) = refl
orth₆₅ₗ1539 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1539 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1539 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1539 = line-bound≡ B₆₅ A₆₅ₗ1539 9 refl

--   叶 1540: 路径 (12, 10, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1540 : Fin 3 → Fin 1
s₆₅ₗ1540 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1541: 路径 (12, 10, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1541 : Fin 3 → Fin 1
s₆₅ₗ1541 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1542: 路径 (12, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1542 : Fin 3 → Fin 1
s₆₅ₗ1542 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1543: 路径 (12, 10, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1543 : Fin 3 → Fin 1
s₆₅ₗ1543 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1544: 路径 (12, 10, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1544 : Fin 1 → Fin 1
s₆₅ₗ1544 = (λ { fzero → fzero })

--   叶 1545: 路径 (12, 10, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1545 : Fin 1 → Fin 1
s₆₅ₗ1545 = (λ { fzero → fzero })

--   叶 1546: 路径 (12, 10, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1546 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1546 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1546 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1546 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1546 fzero fzero = refl
orth₆₅ₗ1546 fzero (fsuc fzero) = refl
orth₆₅ₗ1546 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1546 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1546 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1546 = line-bound≡ B₆₅ A₆₅ₗ1546 9 refl

--   叶 1547: 路径 (12, 10, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1547 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1547 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1547 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1547 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1547 fzero fzero = refl
orth₆₅ₗ1547 fzero (fsuc fzero) = refl
orth₆₅ₗ1547 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1547 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1547 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1547 = line-bound≡ B₆₅ A₆₅ₗ1547 9 refl

--   叶 1548: 路径 (12, 10, 8, 7, 6), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1548 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1548 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ1548 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1548 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1548 fzero fzero = refl
orth₆₅ₗ1548 fzero (fsuc fzero) = refl
orth₆₅ₗ1548 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1548 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1548 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1548 = line-bound≡ B₆₅ A₆₅ₗ1548 9 refl

--   叶 1549: 路径 (12, 10, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1549 : Fin 2 → Fin 1
s₆₅ₗ1549 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1550: 路径 (12, 10, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1550 : Fin 2 → Fin 1
s₆₅ₗ1550 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1551: 路径 (12, 10, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1551 : Fin 3 → Fin 1
s₆₅ₗ1551 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1552: 路径 (12, 10, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1552 : Fin 3 → Fin 1
s₆₅ₗ1552 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1553: 路径 (12, 10, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1553 : Fin 3 → Fin 1
s₆₅ₗ1553 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1554: 路径 (12, 10, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1554 : Fin 3 → Fin 1
s₆₅ₗ1554 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1555: 路径 (12, 10, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1555 : Fin 1 → Fin 1
s₆₅ₗ1555 = (λ { fzero → fzero })

--   叶 1556: 路径 (12, 10, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1556 : Fin 1 → Fin 1
s₆₅ₗ1556 = (λ { fzero → fzero })

--   叶 1557: 路径 (12, 10, 9, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1557 : Fin 3 → Fin 1
s₆₅ₗ1557 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1558: 路径 (12, 10, 9, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1558 : Fin 3 → Fin 1
s₆₅ₗ1558 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1559: 路径 (12, 10, 9, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1559 : Fin 3 → Fin 1
s₆₅ₗ1559 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1560: 路径 (12, 10, 9, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1560 : Fin 3 → Fin 1
s₆₅ₗ1560 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1561: 路径 (12, 10, 9, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1561 : Fin 1 → Fin 1
s₆₅ₗ1561 = (λ { fzero → fzero })

--   叶 1562: 路径 (12, 10, 9, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1562 : Fin 1 → Fin 1
s₆₅ₗ1562 = (λ { fzero → fzero })

--   叶 1563: 路径 (12, 10, 9, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1563 : Fin 2 → Fin 1
s₆₅ₗ1563 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1564: 路径 (12, 10, 9, 5), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1564 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1564 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1564 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1564 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1564 fzero fzero = refl
orth₆₅ₗ1564 fzero (fsuc fzero) = refl
orth₆₅ₗ1564 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1564 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1564 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1564 = line-bound≡ B₆₅ A₆₅ₗ1564 9 refl

--   叶 1565: 路径 (12, 10, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1565 : Fin 3 → Fin 1
s₆₅ₗ1565 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1566: 路径 (12, 10, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1566 : Fin 3 → Fin 1
s₆₅ₗ1566 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1567: 路径 (12, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1567 : Fin 3 → Fin 1
s₆₅ₗ1567 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1568: 路径 (12, 10, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1568 : Fin 3 → Fin 1
s₆₅ₗ1568 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1569: 路径 (12, 10, 9, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1569 : Fin 1 → Fin 1
s₆₅ₗ1569 = (λ { fzero → fzero })

--   叶 1570: 路径 (12, 10, 9, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1570 : Fin 1 → Fin 1
s₆₅ₗ1570 = (λ { fzero → fzero })

--   叶 1571: 路径 (12, 10, 9, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1571 : Fin 3 → Fin 1
s₆₅ₗ1571 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1572: 路径 (12, 10, 9, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1572 : Fin 3 → Fin 1
s₆₅ₗ1572 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1573: 路径 (12, 10, 9, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1573 : Fin 3 → Fin 1
s₆₅ₗ1573 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1574: 路径 (12, 10, 9, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1574 : Fin 3 → Fin 1
s₆₅ₗ1574 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1575: 路径 (12, 10, 9, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1575 : Fin 1 → Fin 1
s₆₅ₗ1575 = (λ { fzero → fzero })

--   叶 1576: 路径 (12, 10, 9, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1576 : Fin 1 → Fin 1
s₆₅ₗ1576 = (λ { fzero → fzero })

--   叶 1577: 路径 (12, 10, 9, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1577 : Fin 2 → Fin 1
s₆₅ₗ1577 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1578: 路径 (12, 10, 9, 6, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1578 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1578 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1578 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1578 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1578 fzero fzero = refl
orth₆₅ₗ1578 fzero (fsuc fzero) = refl
orth₆₅ₗ1578 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1578 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1578 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1578 = line-bound≡ B₆₅ A₆₅ₗ1578 9 refl

--   叶 1579: 路径 (12, 10, 9, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1579 : Fin 2 → Fin 1
s₆₅ₗ1579 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1580: 路径 (12, 10, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1580 : Fin 3 → Fin 1
s₆₅ₗ1580 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1581: 路径 (12, 10, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1581 : Fin 3 → Fin 1
s₆₅ₗ1581 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1582: 路径 (12, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1582 : Fin 3 → Fin 1
s₆₅ₗ1582 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1583: 路径 (12, 10, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1583 : Fin 3 → Fin 1
s₆₅ₗ1583 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1584: 路径 (12, 10, 9, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1584 : Fin 1 → Fin 1
s₆₅ₗ1584 = (λ { fzero → fzero })

--   叶 1585: 路径 (12, 10, 9, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1585 : Fin 1 → Fin 1
s₆₅ₗ1585 = (λ { fzero → fzero })

--   叶 1586: 路径 (12, 10, 9, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1586 : Fin 3 → Fin 1
s₆₅ₗ1586 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1587: 路径 (12, 10, 9, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1587 : Fin 3 → Fin 1
s₆₅ₗ1587 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1588: 路径 (12, 10, 9, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1588 : Fin 3 → Fin 1
s₆₅ₗ1588 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1589: 路径 (12, 10, 9, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1589 : Fin 3 → Fin 1
s₆₅ₗ1589 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1590: 路径 (12, 10, 9, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1590 : Fin 1 → Fin 1
s₆₅ₗ1590 = (λ { fzero → fzero })

--   叶 1591: 路径 (12, 10, 9, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1591 : Fin 1 → Fin 1
s₆₅ₗ1591 = (λ { fzero → fzero })

--   叶 1592: 路径 (12, 10, 9, 7, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1592 : Fin 2 → Fin 1
s₆₅ₗ1592 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1593: 路径 (12, 10, 9, 7, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1593 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1593 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1593 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1593 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1593 fzero fzero = refl
orth₆₅ₗ1593 fzero (fsuc fzero) = refl
orth₆₅ₗ1593 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1593 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1593 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1593 = line-bound≡ B₆₅ A₆₅ₗ1593 9 refl

--   叶 1594: 路径 (12, 10, 9, 7, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1594 : Fin 3 → Fin 1
s₆₅ₗ1594 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1595: 路径 (12, 10, 9, 7, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1595 : Fin 3 → Fin 1
s₆₅ₗ1595 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1596: 路径 (12, 10, 9, 7, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1596 : Fin 3 → Fin 1
s₆₅ₗ1596 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1597: 路径 (12, 10, 9, 7, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1597 : Fin 3 → Fin 1
s₆₅ₗ1597 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1598: 路径 (12, 10, 9, 7, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1598 : Fin 1 → Fin 1
s₆₅ₗ1598 = (λ { fzero → fzero })

--   叶 1599: 路径 (12, 10, 9, 7, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1599 : Fin 1 → Fin 1
s₆₅ₗ1599 = (λ { fzero → fzero })

--   叶 1600: 路径 (12, 10, 9, 7, 6, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1600 : Fin 3 → Fin 1
s₆₅ₗ1600 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1601: 路径 (12, 10, 9, 7, 6, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1601 : Fin 3 → Fin 1
s₆₅ₗ1601 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1602: 路径 (12, 10, 9, 7, 6, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1602 : Fin 3 → Fin 1
s₆₅ₗ1602 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1603: 路径 (12, 10, 9, 7, 6, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1603 : Fin 3 → Fin 1
s₆₅ₗ1603 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1604: 路径 (12, 10, 9, 7, 6, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1604 : Fin 1 → Fin 1
s₆₅ₗ1604 = (λ { fzero → fzero })

--   叶 1605: 路径 (12, 10, 9, 7, 6, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1605 : Fin 1 → Fin 1
s₆₅ₗ1605 = (λ { fzero → fzero })

--   叶 1606: 路径 (12, 10, 9, 7, 6, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1606 : Fin 2 → Fin 1
s₆₅ₗ1606 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1607: 路径 (12, 10, 9, 7, 6, 5), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1607 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1607 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1607 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1607 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1607 fzero fzero = refl
orth₆₅ₗ1607 fzero (fsuc fzero) = refl
orth₆₅ₗ1607 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1607 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1607 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1607 = line-bound≡ B₆₅ A₆₅ₗ1607 9 refl

--   叶 1608: 路径 (12, 10, 9, 7, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1608 : Fin 2 → Fin 1
s₆₅ₗ1608 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1609: 路径 (12, 10, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1609 : Fin 2 → Fin 1
s₆₅ₗ1609 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1610: 路径 (12, 10, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1610 : Fin 3 → Fin 1
s₆₅ₗ1610 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1611: 路径 (12, 10, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1611 : Fin 3 → Fin 1
s₆₅ₗ1611 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1612: 路径 (12, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1612 : Fin 3 → Fin 1
s₆₅ₗ1612 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1613: 路径 (12, 10, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1613 : Fin 3 → Fin 1
s₆₅ₗ1613 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1614: 路径 (12, 10, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1614 : Fin 1 → Fin 1
s₆₅ₗ1614 = (λ { fzero → fzero })

--   叶 1615: 路径 (12, 10, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1615 : Fin 1 → Fin 1
s₆₅ₗ1615 = (λ { fzero → fzero })

--   叶 1616: 路径 (12, 10, 9, 8, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1616 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1616 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1616 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1616 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1616 fzero fzero = refl
orth₆₅ₗ1616 fzero (fsuc fzero) = refl
orth₆₅ₗ1616 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1616 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1616 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1616 = line-bound≡ B₆₅ A₆₅ₗ1616 9 refl

--   叶 1617: 路径 (12, 10, 9, 8, 5), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1617 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1617 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1617 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1617 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1617 fzero fzero = refl
orth₆₅ₗ1617 fzero (fsuc fzero) = refl
orth₆₅ₗ1617 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1617 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1617 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1617 = line-bound≡ B₆₅ A₆₅ₗ1617 9 refl

--   叶 1618: 路径 (12, 10, 9, 8, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1618 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1618 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ1618 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1618 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1618 fzero fzero = refl
orth₆₅ₗ1618 fzero (fsuc fzero) = refl
orth₆₅ₗ1618 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1618 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1618 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1618 = line-bound≡ B₆₅ A₆₅ₗ1618 9 refl

--   叶 1619: 路径 (12, 10, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1619 : Fin 3 → Fin 1
s₆₅ₗ1619 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1620: 路径 (12, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1620 : Fin 3 → Fin 1
s₆₅ₗ1620 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1621: 路径 (12, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1621 : Fin 3 → Fin 1
s₆₅ₗ1621 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1622: 路径 (12, 10, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1622 : Fin 3 → Fin 1
s₆₅ₗ1622 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1623: 路径 (12, 10, 9, 8, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1623 : Fin 1 → Fin 1
s₆₅ₗ1623 = (λ { fzero → fzero })

--   叶 1624: 路径 (12, 10, 9, 8, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1624 : Fin 1 → Fin 1
s₆₅ₗ1624 = (λ { fzero → fzero })

--   叶 1625: 路径 (12, 10, 9, 8, 7, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1625 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1625 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1625 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1625 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1625 fzero fzero = refl
orth₆₅ₗ1625 fzero (fsuc fzero) = refl
orth₆₅ₗ1625 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1625 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1625 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1625 = line-bound≡ B₆₅ A₆₅ₗ1625 9 refl

--   叶 1626: 路径 (12, 10, 9, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1626 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1626 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1626 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1626 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1626 fzero fzero = refl
orth₆₅ₗ1626 fzero (fsuc fzero) = refl
orth₆₅ₗ1626 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1626 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1626 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1626 = line-bound≡ B₆₅ A₆₅ₗ1626 9 refl

--   叶 1627: 路径 (12, 10, 9, 8, 7, 6), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1627 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1627 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ1627 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1627 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1627 fzero fzero = refl
orth₆₅ₗ1627 fzero (fsuc fzero) = refl
orth₆₅ₗ1627 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1627 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1627 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1627 = line-bound≡ B₆₅ A₆₅ₗ1627 9 refl

--   叶 1628: 路径 (12, 10, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1628 : Fin 2 → Fin 1
s₆₅ₗ1628 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1629: 路径 (12, 10, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1629 : Fin 2 → Fin 1
s₆₅ₗ1629 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1630: 路径 (12, 10, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1630 : Fin 2 → Fin 1
s₆₅ₗ1630 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1631: 路径 (12, 10, 10), 选格 [1, 2], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₆₅ₗ1631 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₅ₚ10 c k) ⊗ (ω₆₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1631 fzero fzero = refl
orth₆₅ₗ1631 fzero (fsuc fzero) = refl
orth₆₅ₗ1631 (fsuc fzero) fzero = refl
orth₆₅ₗ1631 (fsuc fzero) (fsuc fzero) = refl

--   叶 1632: 路径 (12, 11, 0, 0, 0), 选格 [2, 3, 4], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1632 : Fin 3 → Fin 1
s₆₅ₗ1632 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1633: 路径 (12, 11, 1, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1633 : Fin 3 → Fin 1
s₆₅ₗ1633 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1634: 路径 (12, 11, 1, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1634 : Fin 3 → Fin 1
s₆₅ₗ1634 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1635: 路径 (12, 11, 1, 1, 1), 选格 [2, 3, 4], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1635 : Fin 3 → Fin 1
s₆₅ₗ1635 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1636: 路径 (12, 11, 2), 选格 [2], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1636 : Fin 1 → Fin 1
s₆₅ₗ1636 = (λ { fzero → fzero })

--   叶 1637: 路径 (12, 11, 3), 选格 [2], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1637 : Fin 1 → Fin 1
s₆₅ₗ1637 = (λ { fzero → fzero })

--   叶 1638: 路径 (12, 11, 4, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1638 : Fin 3 → Fin 1
s₆₅ₗ1638 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1639: 路径 (12, 11, 4, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1639 : Fin 3 → Fin 1
s₆₅ₗ1639 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1640: 路径 (12, 11, 4, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1640 : Fin 3 → Fin 1
s₆₅ₗ1640 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1641: 路径 (12, 11, 4, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1641 : Fin 3 → Fin 1
s₆₅ₗ1641 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1642: 路径 (12, 11, 4, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1642 : Fin 1 → Fin 1
s₆₅ₗ1642 = (λ { fzero → fzero })

--   叶 1643: 路径 (12, 11, 4, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1643 : Fin 1 → Fin 1
s₆₅ₗ1643 = (λ { fzero → fzero })

--   叶 1644: 路径 (12, 11, 4, 4), 选格 [2, 3], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1644 : Fin 2 → Fin 1
s₆₅ₗ1644 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1645: 路径 (12, 11, 5, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1645 : Fin 3 → Fin 1
s₆₅ₗ1645 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1646: 路径 (12, 11, 5, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1646 : Fin 3 → Fin 1
s₆₅ₗ1646 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1647: 路径 (12, 11, 5, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1647 : Fin 3 → Fin 1
s₆₅ₗ1647 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1648: 路径 (12, 11, 5, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1648 : Fin 3 → Fin 1
s₆₅ₗ1648 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1649: 路径 (12, 11, 5, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1649 : Fin 1 → Fin 1
s₆₅ₗ1649 = (λ { fzero → fzero })

--   叶 1650: 路径 (12, 11, 5, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1650 : Fin 1 → Fin 1
s₆₅ₗ1650 = (λ { fzero → fzero })

--   叶 1651: 路径 (12, 11, 5, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1651 : Fin 3 → Fin 1
s₆₅ₗ1651 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1652: 路径 (12, 11, 5, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1652 : Fin 3 → Fin 1
s₆₅ₗ1652 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1653: 路径 (12, 11, 5, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1653 : Fin 3 → Fin 1
s₆₅ₗ1653 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1654: 路径 (12, 11, 5, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1654 : Fin 3 → Fin 1
s₆₅ₗ1654 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1655: 路径 (12, 11, 5, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1655 : Fin 1 → Fin 1
s₆₅ₗ1655 = (λ { fzero → fzero })

--   叶 1656: 路径 (12, 11, 5, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1656 : Fin 1 → Fin 1
s₆₅ₗ1656 = (λ { fzero → fzero })

--   叶 1657: 路径 (12, 11, 5, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1657 : Fin 2 → Fin 1
s₆₅ₗ1657 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1658: 路径 (12, 11, 5, 5), 选格 [2, 3], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1658 : Fin 2 → Fin 1
s₆₅ₗ1658 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1659: 路径 (12, 11, 6, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1659 : Fin 3 → Fin 1
s₆₅ₗ1659 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1660: 路径 (12, 11, 6, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1660 : Fin 3 → Fin 1
s₆₅ₗ1660 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1661: 路径 (12, 11, 6, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1661 : Fin 3 → Fin 1
s₆₅ₗ1661 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1662: 路径 (12, 11, 6, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1662 : Fin 3 → Fin 1
s₆₅ₗ1662 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1663: 路径 (12, 11, 6, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1663 : Fin 1 → Fin 1
s₆₅ₗ1663 = (λ { fzero → fzero })

--   叶 1664: 路径 (12, 11, 6, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1664 : Fin 1 → Fin 1
s₆₅ₗ1664 = (λ { fzero → fzero })

--   叶 1665: 路径 (12, 11, 6, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1665 : Fin 3 → Fin 1
s₆₅ₗ1665 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1666: 路径 (12, 11, 6, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1666 : Fin 3 → Fin 1
s₆₅ₗ1666 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1667: 路径 (12, 11, 6, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1667 : Fin 3 → Fin 1
s₆₅ₗ1667 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1668: 路径 (12, 11, 6, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1668 : Fin 3 → Fin 1
s₆₅ₗ1668 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1669: 路径 (12, 11, 6, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1669 : Fin 1 → Fin 1
s₆₅ₗ1669 = (λ { fzero → fzero })

--   叶 1670: 路径 (12, 11, 6, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1670 : Fin 1 → Fin 1
s₆₅ₗ1670 = (λ { fzero → fzero })

--   叶 1671: 路径 (12, 11, 6, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1671 : Fin 2 → Fin 1
s₆₅ₗ1671 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1672: 路径 (12, 11, 6, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1672 : Fin 3 → Fin 1
s₆₅ₗ1672 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1673: 路径 (12, 11, 6, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1673 : Fin 3 → Fin 1
s₆₅ₗ1673 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1674: 路径 (12, 11, 6, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1674 : Fin 3 → Fin 1
s₆₅ₗ1674 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1675: 路径 (12, 11, 6, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1675 : Fin 3 → Fin 1
s₆₅ₗ1675 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1676: 路径 (12, 11, 6, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1676 : Fin 1 → Fin 1
s₆₅ₗ1676 = (λ { fzero → fzero })

--   叶 1677: 路径 (12, 11, 6, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1677 : Fin 1 → Fin 1
s₆₅ₗ1677 = (λ { fzero → fzero })

--   叶 1678: 路径 (12, 11, 6, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1678 : Fin 3 → Fin 1
s₆₅ₗ1678 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1679: 路径 (12, 11, 6, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1679 : Fin 3 → Fin 1
s₆₅ₗ1679 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1680: 路径 (12, 11, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1680 : Fin 3 → Fin 1
s₆₅ₗ1680 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1681: 路径 (12, 11, 6, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1681 : Fin 3 → Fin 1
s₆₅ₗ1681 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1682: 路径 (12, 11, 6, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1682 : Fin 1 → Fin 1
s₆₅ₗ1682 = (λ { fzero → fzero })

--   叶 1683: 路径 (12, 11, 6, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1683 : Fin 1 → Fin 1
s₆₅ₗ1683 = (λ { fzero → fzero })

--   叶 1684: 路径 (12, 11, 6, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1684 : Fin 2 → Fin 1
s₆₅ₗ1684 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1685: 路径 (12, 11, 6, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1685 : Fin 2 → Fin 1
s₆₅ₗ1685 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1686: 路径 (12, 11, 6, 6), 选格 [2, 3], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1686 : Fin 2 → Fin 1
s₆₅ₗ1686 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1687: 路径 (12, 11, 7, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1687 : Fin 3 → Fin 1
s₆₅ₗ1687 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1688: 路径 (12, 11, 7, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1688 : Fin 3 → Fin 1
s₆₅ₗ1688 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1689: 路径 (12, 11, 7, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1689 : Fin 3 → Fin 1
s₆₅ₗ1689 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1690: 路径 (12, 11, 7, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1690 : Fin 3 → Fin 1
s₆₅ₗ1690 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1691: 路径 (12, 11, 7, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1691 : Fin 1 → Fin 1
s₆₅ₗ1691 = (λ { fzero → fzero })

--   叶 1692: 路径 (12, 11, 7, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1692 : Fin 1 → Fin 1
s₆₅ₗ1692 = (λ { fzero → fzero })

--   叶 1693: 路径 (12, 11, 7, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1693 : Fin 3 → Fin 1
s₆₅ₗ1693 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1694: 路径 (12, 11, 7, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1694 : Fin 3 → Fin 1
s₆₅ₗ1694 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1695: 路径 (12, 11, 7, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1695 : Fin 3 → Fin 1
s₆₅ₗ1695 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1696: 路径 (12, 11, 7, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1696 : Fin 3 → Fin 1
s₆₅ₗ1696 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1697: 路径 (12, 11, 7, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1697 : Fin 1 → Fin 1
s₆₅ₗ1697 = (λ { fzero → fzero })

--   叶 1698: 路径 (12, 11, 7, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1698 : Fin 1 → Fin 1
s₆₅ₗ1698 = (λ { fzero → fzero })

--   叶 1699: 路径 (12, 11, 7, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1699 : Fin 2 → Fin 1
s₆₅ₗ1699 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1700: 路径 (12, 11, 7, 5), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1700 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1700 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1700 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1700 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1700 fzero fzero = refl
orth₆₅ₗ1700 fzero (fsuc fzero) = refl
orth₆₅ₗ1700 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1700 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1700 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1700 = line-bound≡ B₆₅ A₆₅ₗ1700 9 refl

--   叶 1701: 路径 (12, 11, 7, 6), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1701 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1701 fzero = vec₃ T₂ T₂ T₁
orth₆₅ₗ1701 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1701 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1701 fzero fzero = refl
orth₆₅ₗ1701 fzero (fsuc fzero) = refl
orth₆₅ₗ1701 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1701 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1701 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1701 = line-bound≡ B₆₅ A₆₅ₗ1701 9 refl

--   叶 1702: 路径 (12, 11, 7, 7), 选格 [2, 3], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1702 : Fin 2 → Fin 1
s₆₅ₗ1702 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1703: 路径 (12, 11, 8, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1703 : Fin 3 → Fin 1
s₆₅ₗ1703 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1704: 路径 (12, 11, 8, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1704 : Fin 3 → Fin 1
s₆₅ₗ1704 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1705: 路径 (12, 11, 8, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1705 : Fin 3 → Fin 1
s₆₅ₗ1705 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1706: 路径 (12, 11, 8, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1706 : Fin 3 → Fin 1
s₆₅ₗ1706 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1707: 路径 (12, 11, 8, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1707 : Fin 1 → Fin 1
s₆₅ₗ1707 = (λ { fzero → fzero })

--   叶 1708: 路径 (12, 11, 8, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1708 : Fin 1 → Fin 1
s₆₅ₗ1708 = (λ { fzero → fzero })

--   叶 1709: 路径 (12, 11, 8, 4), 选格 [0, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1709 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1709 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1709 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1709 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1709 fzero fzero = refl
orth₆₅ₗ1709 fzero (fsuc fzero) = refl
orth₆₅ₗ1709 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1709 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1709 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1709 = line-bound≡ B₆₅ A₆₅ₗ1709 9 refl

--   叶 1710: 路径 (12, 11, 8, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1710 : Fin 3 → Fin 1
s₆₅ₗ1710 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1711: 路径 (12, 11, 8, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1711 : Fin 3 → Fin 1
s₆₅ₗ1711 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1712: 路径 (12, 11, 8, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1712 : Fin 3 → Fin 1
s₆₅ₗ1712 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1713: 路径 (12, 11, 8, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1713 : Fin 3 → Fin 1
s₆₅ₗ1713 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1714: 路径 (12, 11, 8, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1714 : Fin 1 → Fin 1
s₆₅ₗ1714 = (λ { fzero → fzero })

--   叶 1715: 路径 (12, 11, 8, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1715 : Fin 1 → Fin 1
s₆₅ₗ1715 = (λ { fzero → fzero })

--   叶 1716: 路径 (12, 11, 8, 5, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1716 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1716 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1716 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1716 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1716 fzero fzero = refl
orth₆₅ₗ1716 fzero (fsuc fzero) = refl
orth₆₅ₗ1716 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1716 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1716 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1716 = line-bound≡ B₆₅ A₆₅ₗ1716 9 refl

--   叶 1717: 路径 (12, 11, 8, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1717 : Fin 2 → Fin 1
s₆₅ₗ1717 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1718: 路径 (12, 11, 8, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1718 : Fin 3 → Fin 1
s₆₅ₗ1718 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1719: 路径 (12, 11, 8, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1719 : Fin 3 → Fin 1
s₆₅ₗ1719 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1720: 路径 (12, 11, 8, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1720 : Fin 3 → Fin 1
s₆₅ₗ1720 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1721: 路径 (12, 11, 8, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1721 : Fin 3 → Fin 1
s₆₅ₗ1721 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1722: 路径 (12, 11, 8, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1722 : Fin 1 → Fin 1
s₆₅ₗ1722 = (λ { fzero → fzero })

--   叶 1723: 路径 (12, 11, 8, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1723 : Fin 1 → Fin 1
s₆₅ₗ1723 = (λ { fzero → fzero })

--   叶 1724: 路径 (12, 11, 8, 6, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1724 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1724 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1724 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1724 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1724 fzero fzero = refl
orth₆₅ₗ1724 fzero (fsuc fzero) = refl
orth₆₅ₗ1724 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1724 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1724 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1724 = line-bound≡ B₆₅ A₆₅ₗ1724 9 refl

--   叶 1725: 路径 (12, 11, 8, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1725 : Fin 3 → Fin 1
s₆₅ₗ1725 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1726: 路径 (12, 11, 8, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1726 : Fin 3 → Fin 1
s₆₅ₗ1726 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1727: 路径 (12, 11, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1727 : Fin 3 → Fin 1
s₆₅ₗ1727 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1728: 路径 (12, 11, 8, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1728 : Fin 3 → Fin 1
s₆₅ₗ1728 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1729: 路径 (12, 11, 8, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1729 : Fin 1 → Fin 1
s₆₅ₗ1729 = (λ { fzero → fzero })

--   叶 1730: 路径 (12, 11, 8, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1730 : Fin 1 → Fin 1
s₆₅ₗ1730 = (λ { fzero → fzero })

--   叶 1731: 路径 (12, 11, 8, 6, 5, 4), 选格 [0, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1731 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1731 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1731 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1731 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1731 fzero fzero = refl
orth₆₅ₗ1731 fzero (fsuc fzero) = refl
orth₆₅ₗ1731 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1731 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1731 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1731 = line-bound≡ B₆₅ A₆₅ₗ1731 9 refl

--   叶 1732: 路径 (12, 11, 8, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1732 : Fin 2 → Fin 1
s₆₅ₗ1732 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1733: 路径 (12, 11, 8, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1733 : Fin 2 → Fin 1
s₆₅ₗ1733 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1734: 路径 (12, 11, 8, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1734 : Fin 3 → Fin 1
s₆₅ₗ1734 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1735: 路径 (12, 11, 8, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1735 : Fin 3 → Fin 1
s₆₅ₗ1735 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1736: 路径 (12, 11, 8, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1736 : Fin 3 → Fin 1
s₆₅ₗ1736 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1737: 路径 (12, 11, 8, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1737 : Fin 3 → Fin 1
s₆₅ₗ1737 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1738: 路径 (12, 11, 8, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1738 : Fin 1 → Fin 1
s₆₅ₗ1738 = (λ { fzero → fzero })

--   叶 1739: 路径 (12, 11, 8, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1739 : Fin 1 → Fin 1
s₆₅ₗ1739 = (λ { fzero → fzero })

--   叶 1740: 路径 (12, 11, 8, 7, 4), 选格 [0, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1740 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1740 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1740 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1740 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1740 fzero fzero = refl
orth₆₅ₗ1740 fzero (fsuc fzero) = refl
orth₆₅ₗ1740 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1740 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1740 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1740 = line-bound≡ B₆₅ A₆₅ₗ1740 9 refl

--   叶 1741: 路径 (12, 11, 8, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1741 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1741 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1741 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1741 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1741 fzero fzero = refl
orth₆₅ₗ1741 fzero (fsuc fzero) = refl
orth₆₅ₗ1741 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1741 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1741 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1741 = line-bound≡ B₆₅ A₆₅ₗ1741 9 refl

--   叶 1742: 路径 (12, 11, 8, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1742 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1742 fzero = vec₃ T₂ T₂ T₁
orth₆₅ₗ1742 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1742 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1742 fzero fzero = refl
orth₆₅ₗ1742 fzero (fsuc fzero) = refl
orth₆₅ₗ1742 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1742 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1742 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1742 = line-bound≡ B₆₅ A₆₅ₗ1742 9 refl

--   叶 1743: 路径 (12, 11, 8, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1743 : Fin 2 → Fin 1
s₆₅ₗ1743 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1744: 路径 (12, 11, 8, 8), 选格 [2, 3], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1744 : Fin 2 → Fin 1
s₆₅ₗ1744 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1745: 路径 (12, 11, 9, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1745 : Fin 3 → Fin 1
s₆₅ₗ1745 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1746: 路径 (12, 11, 9, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1746 : Fin 3 → Fin 1
s₆₅ₗ1746 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1747: 路径 (12, 11, 9, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1747 : Fin 3 → Fin 1
s₆₅ₗ1747 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1748: 路径 (12, 11, 9, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1748 : Fin 3 → Fin 1
s₆₅ₗ1748 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1749: 路径 (12, 11, 9, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1749 : Fin 1 → Fin 1
s₆₅ₗ1749 = (λ { fzero → fzero })

--   叶 1750: 路径 (12, 11, 9, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1750 : Fin 1 → Fin 1
s₆₅ₗ1750 = (λ { fzero → fzero })

--   叶 1751: 路径 (12, 11, 9, 4), 选格 [1, 2, 3], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1751 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1751 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1751 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1751 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1751 fzero fzero = refl
orth₆₅ₗ1751 fzero (fsuc fzero) = refl
orth₆₅ₗ1751 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1751 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1751 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1751 = line-bound≡ B₆₅ A₆₅ₗ1751 9 refl

--   叶 1752: 路径 (12, 11, 9, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1752 : Fin 3 → Fin 1
s₆₅ₗ1752 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1753: 路径 (12, 11, 9, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1753 : Fin 3 → Fin 1
s₆₅ₗ1753 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1754: 路径 (12, 11, 9, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1754 : Fin 3 → Fin 1
s₆₅ₗ1754 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1755: 路径 (12, 11, 9, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1755 : Fin 3 → Fin 1
s₆₅ₗ1755 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1756: 路径 (12, 11, 9, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1756 : Fin 1 → Fin 1
s₆₅ₗ1756 = (λ { fzero → fzero })

--   叶 1757: 路径 (12, 11, 9, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1757 : Fin 1 → Fin 1
s₆₅ₗ1757 = (λ { fzero → fzero })

--   叶 1758: 路径 (12, 11, 9, 5, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1758 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1758 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1758 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1758 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1758 fzero fzero = refl
orth₆₅ₗ1758 fzero (fsuc fzero) = refl
orth₆₅ₗ1758 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1758 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1758 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1758 = line-bound≡ B₆₅ A₆₅ₗ1758 9 refl

--   叶 1759: 路径 (12, 11, 9, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1759 : Fin 2 → Fin 1
s₆₅ₗ1759 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1760: 路径 (12, 11, 9, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1760 : Fin 3 → Fin 1
s₆₅ₗ1760 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1761: 路径 (12, 11, 9, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1761 : Fin 3 → Fin 1
s₆₅ₗ1761 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1762: 路径 (12, 11, 9, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1762 : Fin 3 → Fin 1
s₆₅ₗ1762 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1763: 路径 (12, 11, 9, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1763 : Fin 3 → Fin 1
s₆₅ₗ1763 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1764: 路径 (12, 11, 9, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1764 : Fin 1 → Fin 1
s₆₅ₗ1764 = (λ { fzero → fzero })

--   叶 1765: 路径 (12, 11, 9, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1765 : Fin 1 → Fin 1
s₆₅ₗ1765 = (λ { fzero → fzero })

--   叶 1766: 路径 (12, 11, 9, 6, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1766 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1766 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1766 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1766 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1766 fzero fzero = refl
orth₆₅ₗ1766 fzero (fsuc fzero) = refl
orth₆₅ₗ1766 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1766 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1766 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1766 = line-bound≡ B₆₅ A₆₅ₗ1766 9 refl

--   叶 1767: 路径 (12, 11, 9, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1767 : Fin 3 → Fin 1
s₆₅ₗ1767 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1768: 路径 (12, 11, 9, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1768 : Fin 3 → Fin 1
s₆₅ₗ1768 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1769: 路径 (12, 11, 9, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1769 : Fin 3 → Fin 1
s₆₅ₗ1769 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1770: 路径 (12, 11, 9, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1770 : Fin 3 → Fin 1
s₆₅ₗ1770 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1771: 路径 (12, 11, 9, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1771 : Fin 1 → Fin 1
s₆₅ₗ1771 = (λ { fzero → fzero })

--   叶 1772: 路径 (12, 11, 9, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1772 : Fin 1 → Fin 1
s₆₅ₗ1772 = (λ { fzero → fzero })

--   叶 1773: 路径 (12, 11, 9, 6, 5, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1773 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1773 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1773 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1773 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1773 fzero fzero = refl
orth₆₅ₗ1773 fzero (fsuc fzero) = refl
orth₆₅ₗ1773 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1773 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1773 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1773 = line-bound≡ B₆₅ A₆₅ₗ1773 9 refl

--   叶 1774: 路径 (12, 11, 9, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1774 : Fin 2 → Fin 1
s₆₅ₗ1774 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1775: 路径 (12, 11, 9, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1775 : Fin 2 → Fin 1
s₆₅ₗ1775 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1776: 路径 (12, 11, 9, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1776 : Fin 3 → Fin 1
s₆₅ₗ1776 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1777: 路径 (12, 11, 9, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1777 : Fin 3 → Fin 1
s₆₅ₗ1777 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1778: 路径 (12, 11, 9, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1778 : Fin 3 → Fin 1
s₆₅ₗ1778 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1779: 路径 (12, 11, 9, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1779 : Fin 3 → Fin 1
s₆₅ₗ1779 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1780: 路径 (12, 11, 9, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1780 : Fin 1 → Fin 1
s₆₅ₗ1780 = (λ { fzero → fzero })

--   叶 1781: 路径 (12, 11, 9, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1781 : Fin 1 → Fin 1
s₆₅ₗ1781 = (λ { fzero → fzero })

--   叶 1782: 路径 (12, 11, 9, 7, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1782 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1782 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1782 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1782 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1782 fzero fzero = refl
orth₆₅ₗ1782 fzero (fsuc fzero) = refl
orth₆₅ₗ1782 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1782 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1782 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1782 = line-bound≡ B₆₅ A₆₅ₗ1782 9 refl

--   叶 1783: 路径 (12, 11, 9, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1783 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1783 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1783 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1783 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1783 fzero fzero = refl
orth₆₅ₗ1783 fzero (fsuc fzero) = refl
orth₆₅ₗ1783 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1783 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1783 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1783 = line-bound≡ B₆₅ A₆₅ₗ1783 9 refl

--   叶 1784: 路径 (12, 11, 9, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1784 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1784 fzero = vec₃ T₂ T₂ T₁
orth₆₅ₗ1784 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1784 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1784 fzero fzero = refl
orth₆₅ₗ1784 fzero (fsuc fzero) = refl
orth₆₅ₗ1784 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1784 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1784 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1784 = line-bound≡ B₆₅ A₆₅ₗ1784 9 refl

--   叶 1785: 路径 (12, 11, 9, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1785 : Fin 2 → Fin 1
s₆₅ₗ1785 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1786: 路径 (12, 11, 9, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1786 : Fin 3 → Fin 1
s₆₅ₗ1786 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1787: 路径 (12, 11, 9, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1787 : Fin 3 → Fin 1
s₆₅ₗ1787 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1788: 路径 (12, 11, 9, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1788 : Fin 3 → Fin 1
s₆₅ₗ1788 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1789: 路径 (12, 11, 9, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1789 : Fin 3 → Fin 1
s₆₅ₗ1789 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1790: 路径 (12, 11, 9, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1790 : Fin 1 → Fin 1
s₆₅ₗ1790 = (λ { fzero → fzero })

--   叶 1791: 路径 (12, 11, 9, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1791 : Fin 1 → Fin 1
s₆₅ₗ1791 = (λ { fzero → fzero })

--   叶 1792: 路径 (12, 11, 9, 8, 4), 选格 [1, 2, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1792 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1792 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1792 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1792 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1792 fzero fzero = refl
orth₆₅ₗ1792 fzero (fsuc fzero) = refl
orth₆₅ₗ1792 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1792 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1792 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1792 = line-bound≡ B₆₅ A₆₅ₗ1792 9 refl

--   叶 1793: 路径 (12, 11, 9, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1793 : Fin 3 → Fin 1
s₆₅ₗ1793 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1794: 路径 (12, 11, 9, 8, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1794 : Fin 3 → Fin 1
s₆₅ₗ1794 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1795: 路径 (12, 11, 9, 8, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1795 : Fin 3 → Fin 1
s₆₅ₗ1795 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1796: 路径 (12, 11, 9, 8, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1796 : Fin 3 → Fin 1
s₆₅ₗ1796 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1797: 路径 (12, 11, 9, 8, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1797 : Fin 1 → Fin 1
s₆₅ₗ1797 = (λ { fzero → fzero })

--   叶 1798: 路径 (12, 11, 9, 8, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1798 : Fin 1 → Fin 1
s₆₅ₗ1798 = (λ { fzero → fzero })

--   叶 1799: 路径 (12, 11, 9, 8, 5, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1799 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1799 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1799 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1799 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1799 fzero fzero = refl
orth₆₅ₗ1799 fzero (fsuc fzero) = refl
orth₆₅ₗ1799 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1799 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1799 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1799 = line-bound≡ B₆₅ A₆₅ₗ1799 9 refl

--   叶 1800: 路径 (12, 11, 9, 8, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1800 : Fin 2 → Fin 1
s₆₅ₗ1800 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1801: 路径 (12, 11, 9, 8, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1801 : Fin 3 → Fin 1
s₆₅ₗ1801 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1802: 路径 (12, 11, 9, 8, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1802 : Fin 3 → Fin 1
s₆₅ₗ1802 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1803: 路径 (12, 11, 9, 8, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1803 : Fin 3 → Fin 1
s₆₅ₗ1803 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1804: 路径 (12, 11, 9, 8, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1804 : Fin 3 → Fin 1
s₆₅ₗ1804 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1805: 路径 (12, 11, 9, 8, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1805 : Fin 1 → Fin 1
s₆₅ₗ1805 = (λ { fzero → fzero })

--   叶 1806: 路径 (12, 11, 9, 8, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1806 : Fin 1 → Fin 1
s₆₅ₗ1806 = (λ { fzero → fzero })

--   叶 1807: 路径 (12, 11, 9, 8, 6, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1807 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1807 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1807 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1807 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1807 fzero fzero = refl
orth₆₅ₗ1807 fzero (fsuc fzero) = refl
orth₆₅ₗ1807 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1807 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1807 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1807 = line-bound≡ B₆₅ A₆₅ₗ1807 9 refl

--   叶 1808: 路径 (12, 11, 9, 8, 6, 5, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1808 : Fin 3 → Fin 1
s₆₅ₗ1808 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1809: 路径 (12, 11, 9, 8, 6, 5, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1809 : Fin 3 → Fin 1
s₆₅ₗ1809 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1810: 路径 (12, 11, 9, 8, 6, 5, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1810 : Fin 3 → Fin 1
s₆₅ₗ1810 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1811: 路径 (12, 11, 9, 8, 6, 5, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1811 : Fin 3 → Fin 1
s₆₅ₗ1811 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1812: 路径 (12, 11, 9, 8, 6, 5, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1812 : Fin 1 → Fin 1
s₆₅ₗ1812 = (λ { fzero → fzero })

--   叶 1813: 路径 (12, 11, 9, 8, 6, 5, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1813 : Fin 1 → Fin 1
s₆₅ₗ1813 = (λ { fzero → fzero })

--   叶 1814: 路径 (12, 11, 9, 8, 6, 5, 4), 选格 [0, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1814 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1814 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1814 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1814 c k) ⊗ (ω₆₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1814 fzero fzero = refl
orth₆₅ₗ1814 fzero (fsuc fzero) = refl
orth₆₅ₗ1814 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1814 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1814 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1814 = line-bound≡ B₆₅ A₆₅ₗ1814 9 refl

--   叶 1815: 路径 (12, 11, 9, 8, 6, 5, 5), 选格 [5, 6], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1815 : Fin 2 → Fin 1
s₆₅ₗ1815 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1816: 路径 (12, 11, 9, 8, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1816 : Fin 2 → Fin 1
s₆₅ₗ1816 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1817: 路径 (12, 11, 9, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1817 : Fin 3 → Fin 1
s₆₅ₗ1817 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1818: 路径 (12, 11, 9, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1818 : Fin 3 → Fin 1
s₆₅ₗ1818 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1819: 路径 (12, 11, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1819 : Fin 3 → Fin 1
s₆₅ₗ1819 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1820: 路径 (12, 11, 9, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1820 : Fin 3 → Fin 1
s₆₅ₗ1820 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1821: 路径 (12, 11, 9, 8, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1821 : Fin 1 → Fin 1
s₆₅ₗ1821 = (λ { fzero → fzero })

--   叶 1822: 路径 (12, 11, 9, 8, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1822 : Fin 1 → Fin 1
s₆₅ₗ1822 = (λ { fzero → fzero })

--   叶 1823: 路径 (12, 11, 9, 8, 7, 4), 选格 [1, 2, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1823 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1823 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1823 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1823 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1823 fzero fzero = refl
orth₆₅ₗ1823 fzero (fsuc fzero) = refl
orth₆₅ₗ1823 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1823 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1823 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1823 = line-bound≡ B₆₅ A₆₅ₗ1823 9 refl

--   叶 1824: 路径 (12, 11, 9, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1824 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1824 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1824 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1824 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1824 fzero fzero = refl
orth₆₅ₗ1824 fzero (fsuc fzero) = refl
orth₆₅ₗ1824 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1824 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1824 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1824 = line-bound≡ B₆₅ A₆₅ₗ1824 9 refl

--   叶 1825: 路径 (12, 11, 9, 8, 7, 6), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1825 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1825 fzero = vec₃ T₂ T₂ T₁
orth₆₅ₗ1825 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1825 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1825 fzero fzero = refl
orth₆₅ₗ1825 fzero (fsuc fzero) = refl
orth₆₅ₗ1825 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1825 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1825 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1825 = line-bound≡ B₆₅ A₆₅ₗ1825 9 refl

--   叶 1826: 路径 (12, 11, 9, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1826 : Fin 2 → Fin 1
s₆₅ₗ1826 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1827: 路径 (12, 11, 9, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1827 : Fin 2 → Fin 1
s₆₅ₗ1827 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1828: 路径 (12, 11, 9, 9), 选格 [2, 3], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1828 : Fin 2 → Fin 1
s₆₅ₗ1828 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1829: 路径 (12, 11, 10, 0, 0, 0), 选格 [3, 4, 5], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1829 : Fin 3 → Fin 1
s₆₅ₗ1829 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1830: 路径 (12, 11, 10, 1, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1830 : Fin 3 → Fin 1
s₆₅ₗ1830 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1831: 路径 (12, 11, 10, 1, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1831 : Fin 3 → Fin 1
s₆₅ₗ1831 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1832: 路径 (12, 11, 10, 1, 1, 1), 选格 [3, 4, 5], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1832 : Fin 3 → Fin 1
s₆₅ₗ1832 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1833: 路径 (12, 11, 10, 2), 选格 [3], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1833 : Fin 1 → Fin 1
s₆₅ₗ1833 = (λ { fzero → fzero })

--   叶 1834: 路径 (12, 11, 10, 3), 选格 [3], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1834 : Fin 1 → Fin 1
s₆₅ₗ1834 = (λ { fzero → fzero })

--   叶 1835: 路径 (12, 11, 10, 4, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1835 : Fin 3 → Fin 1
s₆₅ₗ1835 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1836: 路径 (12, 11, 10, 4, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1836 : Fin 3 → Fin 1
s₆₅ₗ1836 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1837: 路径 (12, 11, 10, 4, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1837 : Fin 3 → Fin 1
s₆₅ₗ1837 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1838: 路径 (12, 11, 10, 4, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1838 : Fin 3 → Fin 1
s₆₅ₗ1838 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1839: 路径 (12, 11, 10, 4, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1839 : Fin 1 → Fin 1
s₆₅ₗ1839 = (λ { fzero → fzero })

--   叶 1840: 路径 (12, 11, 10, 4, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1840 : Fin 1 → Fin 1
s₆₅ₗ1840 = (λ { fzero → fzero })

--   叶 1841: 路径 (12, 11, 10, 4, 4), 选格 [3, 4], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1841 : Fin 2 → Fin 1
s₆₅ₗ1841 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1842: 路径 (12, 11, 10, 5, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1842 : Fin 3 → Fin 1
s₆₅ₗ1842 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1843: 路径 (12, 11, 10, 5, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1843 : Fin 3 → Fin 1
s₆₅ₗ1843 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1844: 路径 (12, 11, 10, 5, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1844 : Fin 3 → Fin 1
s₆₅ₗ1844 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1845: 路径 (12, 11, 10, 5, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1845 : Fin 3 → Fin 1
s₆₅ₗ1845 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1846: 路径 (12, 11, 10, 5, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1846 : Fin 1 → Fin 1
s₆₅ₗ1846 = (λ { fzero → fzero })

--   叶 1847: 路径 (12, 11, 10, 5, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1847 : Fin 1 → Fin 1
s₆₅ₗ1847 = (λ { fzero → fzero })

--   叶 1848: 路径 (12, 11, 10, 5, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1848 : Fin 3 → Fin 1
s₆₅ₗ1848 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1849: 路径 (12, 11, 10, 5, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1849 : Fin 3 → Fin 1
s₆₅ₗ1849 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1850: 路径 (12, 11, 10, 5, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1850 : Fin 3 → Fin 1
s₆₅ₗ1850 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1851: 路径 (12, 11, 10, 5, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1851 : Fin 3 → Fin 1
s₆₅ₗ1851 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1852: 路径 (12, 11, 10, 5, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1852 : Fin 1 → Fin 1
s₆₅ₗ1852 = (λ { fzero → fzero })

--   叶 1853: 路径 (12, 11, 10, 5, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1853 : Fin 1 → Fin 1
s₆₅ₗ1853 = (λ { fzero → fzero })

--   叶 1854: 路径 (12, 11, 10, 5, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1854 : Fin 2 → Fin 1
s₆₅ₗ1854 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1855: 路径 (12, 11, 10, 5, 5), 选格 [3, 4], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1855 : Fin 2 → Fin 1
s₆₅ₗ1855 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1856: 路径 (12, 11, 10, 6, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1856 : Fin 3 → Fin 1
s₆₅ₗ1856 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1857: 路径 (12, 11, 10, 6, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1857 : Fin 3 → Fin 1
s₆₅ₗ1857 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1858: 路径 (12, 11, 10, 6, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1858 : Fin 3 → Fin 1
s₆₅ₗ1858 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1859: 路径 (12, 11, 10, 6, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1859 : Fin 3 → Fin 1
s₆₅ₗ1859 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1860: 路径 (12, 11, 10, 6, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1860 : Fin 1 → Fin 1
s₆₅ₗ1860 = (λ { fzero → fzero })

--   叶 1861: 路径 (12, 11, 10, 6, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1861 : Fin 1 → Fin 1
s₆₅ₗ1861 = (λ { fzero → fzero })

--   叶 1862: 路径 (12, 11, 10, 6, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1862 : Fin 3 → Fin 1
s₆₅ₗ1862 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1863: 路径 (12, 11, 10, 6, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1863 : Fin 3 → Fin 1
s₆₅ₗ1863 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1864: 路径 (12, 11, 10, 6, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1864 : Fin 3 → Fin 1
s₆₅ₗ1864 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1865: 路径 (12, 11, 10, 6, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1865 : Fin 3 → Fin 1
s₆₅ₗ1865 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1866: 路径 (12, 11, 10, 6, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1866 : Fin 1 → Fin 1
s₆₅ₗ1866 = (λ { fzero → fzero })

--   叶 1867: 路径 (12, 11, 10, 6, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1867 : Fin 1 → Fin 1
s₆₅ₗ1867 = (λ { fzero → fzero })

--   叶 1868: 路径 (12, 11, 10, 6, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1868 : Fin 2 → Fin 1
s₆₅ₗ1868 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1869: 路径 (12, 11, 10, 6, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1869 : Fin 3 → Fin 1
s₆₅ₗ1869 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1870: 路径 (12, 11, 10, 6, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1870 : Fin 3 → Fin 1
s₆₅ₗ1870 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1871: 路径 (12, 11, 10, 6, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1871 : Fin 3 → Fin 1
s₆₅ₗ1871 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1872: 路径 (12, 11, 10, 6, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1872 : Fin 3 → Fin 1
s₆₅ₗ1872 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1873: 路径 (12, 11, 10, 6, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1873 : Fin 1 → Fin 1
s₆₅ₗ1873 = (λ { fzero → fzero })

--   叶 1874: 路径 (12, 11, 10, 6, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1874 : Fin 1 → Fin 1
s₆₅ₗ1874 = (λ { fzero → fzero })

--   叶 1875: 路径 (12, 11, 10, 6, 5, 4, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1875 : Fin 3 → Fin 1
s₆₅ₗ1875 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1876: 路径 (12, 11, 10, 6, 5, 4, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1876 : Fin 3 → Fin 1
s₆₅ₗ1876 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1877: 路径 (12, 11, 10, 6, 5, 4, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1877 : Fin 3 → Fin 1
s₆₅ₗ1877 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1878: 路径 (12, 11, 10, 6, 5, 4, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1878 : Fin 3 → Fin 1
s₆₅ₗ1878 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1879: 路径 (12, 11, 10, 6, 5, 4, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1879 : Fin 1 → Fin 1
s₆₅ₗ1879 = (λ { fzero → fzero })

--   叶 1880: 路径 (12, 11, 10, 6, 5, 4, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1880 : Fin 1 → Fin 1
s₆₅ₗ1880 = (λ { fzero → fzero })

--   叶 1881: 路径 (12, 11, 10, 6, 5, 4, 4), 选格 [5, 6], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1881 : Fin 2 → Fin 1
s₆₅ₗ1881 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1882: 路径 (12, 11, 10, 6, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1882 : Fin 2 → Fin 1
s₆₅ₗ1882 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1883: 路径 (12, 11, 10, 6, 6), 选格 [3, 4], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1883 : Fin 2 → Fin 1
s₆₅ₗ1883 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1884: 路径 (12, 11, 10, 7, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1884 : Fin 3 → Fin 1
s₆₅ₗ1884 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1885: 路径 (12, 11, 10, 7, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1885 : Fin 3 → Fin 1
s₆₅ₗ1885 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1886: 路径 (12, 11, 10, 7, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1886 : Fin 3 → Fin 1
s₆₅ₗ1886 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1887: 路径 (12, 11, 10, 7, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1887 : Fin 3 → Fin 1
s₆₅ₗ1887 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1888: 路径 (12, 11, 10, 7, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1888 : Fin 1 → Fin 1
s₆₅ₗ1888 = (λ { fzero → fzero })

--   叶 1889: 路径 (12, 11, 10, 7, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1889 : Fin 1 → Fin 1
s₆₅ₗ1889 = (λ { fzero → fzero })

--   叶 1890: 路径 (12, 11, 10, 7, 4, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1890 : Fin 3 → Fin 1
s₆₅ₗ1890 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1891: 路径 (12, 11, 10, 7, 4, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1891 : Fin 3 → Fin 1
s₆₅ₗ1891 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1892: 路径 (12, 11, 10, 7, 4, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1892 : Fin 3 → Fin 1
s₆₅ₗ1892 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1893: 路径 (12, 11, 10, 7, 4, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1893 : Fin 3 → Fin 1
s₆₅ₗ1893 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1894: 路径 (12, 11, 10, 7, 4, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1894 : Fin 1 → Fin 1
s₆₅ₗ1894 = (λ { fzero → fzero })

--   叶 1895: 路径 (12, 11, 10, 7, 4, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1895 : Fin 1 → Fin 1
s₆₅ₗ1895 = (λ { fzero → fzero })

--   叶 1896: 路径 (12, 11, 10, 7, 4, 4), 选格 [4, 5], 平面, 块 4; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1896 : Fin 2 → Fin 1
s₆₅ₗ1896 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1897: 路径 (12, 11, 10, 7, 5), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1897 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1897 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1897 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1897 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1897 fzero fzero = refl
orth₆₅ₗ1897 fzero (fsuc fzero) = refl
orth₆₅ₗ1897 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1897 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1897 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1897 = line-bound≡ B₆₅ A₆₅ₗ1897 9 refl

--   叶 1898: 路径 (12, 11, 10, 7, 6), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1898 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1898 fzero = vec₃ T₂ T₂ T₁
orth₆₅ₗ1898 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1898 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1898 fzero fzero = refl
orth₆₅ₗ1898 fzero (fsuc fzero) = refl
orth₆₅ₗ1898 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1898 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1898 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1898 = line-bound≡ B₆₅ A₆₅ₗ1898 9 refl

--   叶 1899: 路径 (12, 11, 10, 7, 7), 选格 [3, 4], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1899 : Fin 2 → Fin 1
s₆₅ₗ1899 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1900: 路径 (12, 11, 10, 8, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1900 : Fin 3 → Fin 1
s₆₅ₗ1900 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1901: 路径 (12, 11, 10, 8, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1901 : Fin 3 → Fin 1
s₆₅ₗ1901 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1902: 路径 (12, 11, 10, 8, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1902 : Fin 3 → Fin 1
s₆₅ₗ1902 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1903: 路径 (12, 11, 10, 8, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1903 : Fin 3 → Fin 1
s₆₅ₗ1903 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1904: 路径 (12, 11, 10, 8, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1904 : Fin 1 → Fin 1
s₆₅ₗ1904 = (λ { fzero → fzero })

--   叶 1905: 路径 (12, 11, 10, 8, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1905 : Fin 1 → Fin 1
s₆₅ₗ1905 = (λ { fzero → fzero })

--   叶 1906: 路径 (12, 11, 10, 8, 4), 选格 [0, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1906 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1906 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1906 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1906 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1906 fzero fzero = refl
orth₆₅ₗ1906 fzero (fsuc fzero) = refl
orth₆₅ₗ1906 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1906 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1906 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1906 = line-bound≡ B₆₅ A₆₅ₗ1906 9 refl

--   叶 1907: 路径 (12, 11, 10, 8, 5, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1907 : Fin 3 → Fin 1
s₆₅ₗ1907 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1908: 路径 (12, 11, 10, 8, 5, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1908 : Fin 3 → Fin 1
s₆₅ₗ1908 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1909: 路径 (12, 11, 10, 8, 5, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1909 : Fin 3 → Fin 1
s₆₅ₗ1909 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1910: 路径 (12, 11, 10, 8, 5, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1910 : Fin 3 → Fin 1
s₆₅ₗ1910 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1911: 路径 (12, 11, 10, 8, 5, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1911 : Fin 1 → Fin 1
s₆₅ₗ1911 = (λ { fzero → fzero })

--   叶 1912: 路径 (12, 11, 10, 8, 5, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1912 : Fin 1 → Fin 1
s₆₅ₗ1912 = (λ { fzero → fzero })

--   叶 1913: 路径 (12, 11, 10, 8, 5, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1913 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1913 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1913 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1913 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1913 fzero fzero = refl
orth₆₅ₗ1913 fzero (fsuc fzero) = refl
orth₆₅ₗ1913 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1913 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1913 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1913 = line-bound≡ B₆₅ A₆₅ₗ1913 9 refl

--   叶 1914: 路径 (12, 11, 10, 8, 5, 5), 选格 [4, 5], 平面, 块 5; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1914 : Fin 2 → Fin 1
s₆₅ₗ1914 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1915: 路径 (12, 11, 10, 8, 6), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1915 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1915 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ1915 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1915 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1915 fzero fzero = refl
orth₆₅ₗ1915 fzero (fsuc fzero) = refl
orth₆₅ₗ1915 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1915 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1915 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1915 = line-bound≡ B₆₅ A₆₅ₗ1915 9 refl

--   叶 1916: 路径 (12, 11, 10, 8, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1916 : Fin 3 → Fin 1
s₆₅ₗ1916 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1917: 路径 (12, 11, 10, 8, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1917 : Fin 3 → Fin 1
s₆₅ₗ1917 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1918: 路径 (12, 11, 10, 8, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1918 : Fin 3 → Fin 1
s₆₅ₗ1918 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1919: 路径 (12, 11, 10, 8, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1919 : Fin 3 → Fin 1
s₆₅ₗ1919 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1920: 路径 (12, 11, 10, 8, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1920 : Fin 1 → Fin 1
s₆₅ₗ1920 = (λ { fzero → fzero })

--   叶 1921: 路径 (12, 11, 10, 8, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1921 : Fin 1 → Fin 1
s₆₅ₗ1921 = (λ { fzero → fzero })

--   叶 1922: 路径 (12, 11, 10, 8, 7, 4), 选格 [0, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1922 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1922 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1922 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1922 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1922 fzero fzero = refl
orth₆₅ₗ1922 fzero (fsuc fzero) = refl
orth₆₅ₗ1922 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1922 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1922 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1922 = line-bound≡ B₆₅ A₆₅ₗ1922 9 refl

--   叶 1923: 路径 (12, 11, 10, 8, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1923 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1923 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1923 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1923 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1923 fzero fzero = refl
orth₆₅ₗ1923 fzero (fsuc fzero) = refl
orth₆₅ₗ1923 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1923 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1923 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1923 = line-bound≡ B₆₅ A₆₅ₗ1923 9 refl

--   叶 1924: 路径 (12, 11, 10, 8, 7, 6), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1924 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1924 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ1924 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1924 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1924 fzero fzero = refl
orth₆₅ₗ1924 fzero (fsuc fzero) = refl
orth₆₅ₗ1924 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1924 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1924 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1924 = line-bound≡ B₆₅ A₆₅ₗ1924 9 refl

--   叶 1925: 路径 (12, 11, 10, 8, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1925 : Fin 2 → Fin 1
s₆₅ₗ1925 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1926: 路径 (12, 11, 10, 8, 8), 选格 [3, 4], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1926 : Fin 2 → Fin 1
s₆₅ₗ1926 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1927: 路径 (12, 11, 10, 9, 0, 0, 0), 选格 [4, 5, 6], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1927 : Fin 3 → Fin 1
s₆₅ₗ1927 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1928: 路径 (12, 11, 10, 9, 1, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1928 : Fin 3 → Fin 1
s₆₅ₗ1928 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1929: 路径 (12, 11, 10, 9, 1, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1929 : Fin 3 → Fin 1
s₆₅ₗ1929 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1930: 路径 (12, 11, 10, 9, 1, 1, 1), 选格 [4, 5, 6], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1930 : Fin 3 → Fin 1
s₆₅ₗ1930 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1931: 路径 (12, 11, 10, 9, 2), 选格 [4], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1931 : Fin 1 → Fin 1
s₆₅ₗ1931 = (λ { fzero → fzero })

--   叶 1932: 路径 (12, 11, 10, 9, 3), 选格 [4], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1932 : Fin 1 → Fin 1
s₆₅ₗ1932 = (λ { fzero → fzero })

--   叶 1933: 路径 (12, 11, 10, 9, 4), 选格 [1, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1933 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1933 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1933 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1933 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1933 fzero fzero = refl
orth₆₅ₗ1933 fzero (fsuc fzero) = refl
orth₆₅ₗ1933 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1933 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1933 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1933 = line-bound≡ B₆₅ A₆₅ₗ1933 9 refl

--   叶 1934: 路径 (12, 11, 10, 9, 5), 选格 [2, 3, 4], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1934 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1934 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1934 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1934 c k) ⊗ (ω₆₅ (path-nth (((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1934 fzero fzero = refl
orth₆₅ₗ1934 fzero (fsuc fzero) = refl
orth₆₅ₗ1934 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1934 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1934 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1934 = line-bound≡ B₆₅ A₆₅ₗ1934 9 refl

--   叶 1935: 路径 (12, 11, 10, 9, 6, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1935 : Fin 3 → Fin 1
s₆₅ₗ1935 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1936: 路径 (12, 11, 10, 9, 6, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1936 : Fin 3 → Fin 1
s₆₅ₗ1936 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1937: 路径 (12, 11, 10, 9, 6, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1937 : Fin 3 → Fin 1
s₆₅ₗ1937 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1938: 路径 (12, 11, 10, 9, 6, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1938 : Fin 3 → Fin 1
s₆₅ₗ1938 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1939: 路径 (12, 11, 10, 9, 6, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1939 : Fin 1 → Fin 1
s₆₅ₗ1939 = (λ { fzero → fzero })

--   叶 1940: 路径 (12, 11, 10, 9, 6, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1940 : Fin 1 → Fin 1
s₆₅ₗ1940 = (λ { fzero → fzero })

--   叶 1941: 路径 (12, 11, 10, 9, 6, 4), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1941 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1941 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1941 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1941 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1941 fzero fzero = refl
orth₆₅ₗ1941 fzero (fsuc fzero) = refl
orth₆₅ₗ1941 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1941 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1941 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1941 = line-bound≡ B₆₅ A₆₅ₗ1941 9 refl

--   叶 1942: 路径 (12, 11, 10, 9, 6, 5), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1942 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1942 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1942 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1942 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1942 fzero fzero = refl
orth₆₅ₗ1942 fzero (fsuc fzero) = refl
orth₆₅ₗ1942 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1942 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1942 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1942 = line-bound≡ B₆₅ A₆₅ₗ1942 9 refl

--   叶 1943: 路径 (12, 11, 10, 9, 6, 6), 选格 [4, 5], 平面, 块 6; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1943 : Fin 2 → Fin 1
s₆₅ₗ1943 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1944: 路径 (12, 11, 10, 9, 7, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1944 : Fin 3 → Fin 1
s₆₅ₗ1944 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1945: 路径 (12, 11, 10, 9, 7, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1945 : Fin 3 → Fin 1
s₆₅ₗ1945 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1946: 路径 (12, 11, 10, 9, 7, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1946 : Fin 3 → Fin 1
s₆₅ₗ1946 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1947: 路径 (12, 11, 10, 9, 7, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1947 : Fin 3 → Fin 1
s₆₅ₗ1947 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1948: 路径 (12, 11, 10, 9, 7, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1948 : Fin 1 → Fin 1
s₆₅ₗ1948 = (λ { fzero → fzero })

--   叶 1949: 路径 (12, 11, 10, 9, 7, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1949 : Fin 1 → Fin 1
s₆₅ₗ1949 = (λ { fzero → fzero })

--   叶 1950: 路径 (12, 11, 10, 9, 7, 4), 选格 [1, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1950 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1950 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1950 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1950 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1950 fzero fzero = refl
orth₆₅ₗ1950 fzero (fsuc fzero) = refl
orth₆₅ₗ1950 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1950 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1950 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1950 = line-bound≡ B₆₅ A₆₅ₗ1950 9 refl

--   叶 1951: 路径 (12, 11, 10, 9, 7, 5), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1951 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1951 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1951 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1951 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1951 fzero fzero = refl
orth₆₅ₗ1951 fzero (fsuc fzero) = refl
orth₆₅ₗ1951 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1951 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1951 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1951 = line-bound≡ B₆₅ A₆₅ₗ1951 9 refl

--   叶 1952: 路径 (12, 11, 10, 9, 7, 6), 选格 [1, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1952 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1952 fzero = vec₃ T₂ T₂ T₁
orth₆₅ₗ1952 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1952 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1952 fzero fzero = refl
orth₆₅ₗ1952 fzero (fsuc fzero) = refl
orth₆₅ₗ1952 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1952 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1952 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1952 = line-bound≡ B₆₅ A₆₅ₗ1952 9 refl

--   叶 1953: 路径 (12, 11, 10, 9, 7, 7), 选格 [4, 5], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1953 : Fin 2 → Fin 1
s₆₅ₗ1953 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1954: 路径 (12, 11, 10, 9, 8, 0, 0, 0), 选格 [5, 6, 7], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1954 : Fin 3 → Fin 1
s₆₅ₗ1954 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1955: 路径 (12, 11, 10, 9, 8, 1, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1955 : Fin 3 → Fin 1
s₆₅ₗ1955 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1956: 路径 (12, 11, 10, 9, 8, 1, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1956 : Fin 3 → Fin 1
s₆₅ₗ1956 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1957: 路径 (12, 11, 10, 9, 8, 1, 1, 1), 选格 [5, 6, 7], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1957 : Fin 3 → Fin 1
s₆₅ₗ1957 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1958: 路径 (12, 11, 10, 9, 8, 2), 选格 [5], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1958 : Fin 1 → Fin 1
s₆₅ₗ1958 = (λ { fzero → fzero })

--   叶 1959: 路径 (12, 11, 10, 9, 8, 3), 选格 [5], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1959 : Fin 1 → Fin 1
s₆₅ₗ1959 = (λ { fzero → fzero })

--   叶 1960: 路径 (12, 11, 10, 9, 8, 4), 选格 [0, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1960 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1960 fzero = vec₃ T₂ T₀ T₁
orth₆₅ₗ1960 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1960 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1960 fzero fzero = refl
orth₆₅ₗ1960 fzero (fsuc fzero) = refl
orth₆₅ₗ1960 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1960 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1960 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1960 = line-bound≡ B₆₅ A₆₅ₗ1960 9 refl

--   叶 1961: 路径 (12, 11, 10, 9, 8, 5), 选格 [2, 3, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1961 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1961 fzero = vec₃ T₂ T₁ T₁
orth₆₅ₗ1961 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1961 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero q)) k)) ≡ T₀
orth₆₅ₗ1961 fzero fzero = refl
orth₆₅ₗ1961 fzero (fsuc fzero) = refl
orth₆₅ₗ1961 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1961 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1961 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1961 = line-bound≡ B₆₅ A₆₅ₗ1961 9 refl

--   叶 1962: 路径 (12, 11, 10, 9, 8, 6), 选格 [2, 4, 5], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1962 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1962 fzero = vec₃ T₁ T₁ T₁
orth₆₅ₗ1962 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1962 c k) ⊗ (ω₆₅ (path-nth ((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1962 fzero fzero = refl
orth₆₅ₗ1962 fzero (fsuc fzero) = refl
orth₆₅ₗ1962 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1962 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1962 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1962 = line-bound≡ B₆₅ A₆₅ₗ1962 9 refl

--   叶 1963: 路径 (12, 11, 10, 9, 8, 7, 0, 0, 0), 选格 [6, 7, 8], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1963 : Fin 3 → Fin 1
s₆₅ₗ1963 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1964: 路径 (12, 11, 10, 9, 8, 7, 1, 0, 0, 0), 选格 [7, 8, 9], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1964 : Fin 3 → Fin 1
s₆₅ₗ1964 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1965: 路径 (12, 11, 10, 9, 8, 7, 1, 1, 0, 0, 0), 选格 [8, 9, 10], 平面, 块 0; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1965 : Fin 3 → Fin 1
s₆₅ₗ1965 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1966: 路径 (12, 11, 10, 9, 8, 7, 1, 1, 1), 选格 [6, 7, 8], 平面, 块 1; 证书: 轨道 10（flatten, 9）
--   格 → 编号: [0, 0, 0]
s₆₅ₗ1966 : Fin 3 → Fin 1
s₆₅ₗ1966 = (λ { fzero → fzero ; (fsuc fzero) → fzero ; (fsuc (fsuc fzero)) → fzero })

--   叶 1967: 路径 (12, 11, 10, 9, 8, 7, 2), 选格 [6], 平面, 块 2; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1967 : Fin 1 → Fin 1
s₆₅ₗ1967 = (λ { fzero → fzero })

--   叶 1968: 路径 (12, 11, 10, 9, 8, 7, 3), 选格 [6], 平面, 块 3; 证书: 轨道 13（backtracking, 11）
--   格 → 编号: [0]
s₆₅ₗ1968 : Fin 1 → Fin 1
s₆₅ₗ1968 = (λ { fzero → fzero })

--   叶 1969: 路径 (12, 11, 10, 9, 8, 7, 4), 选格 [1, 3, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1969 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1969 fzero = vec₃ T₁ T₀ T₁
orth₆₅ₗ1969 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1969 c k) ⊗ (ω₆₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc fzero))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero q)) k)) ≡ T₀
orth₆₅ₗ1969 fzero fzero = refl
orth₆₅ₗ1969 fzero (fsuc fzero) = refl
orth₆₅ₗ1969 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1969 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1969 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1969 = line-bound≡ B₆₅ A₆₅ₗ1969 9 refl

--   叶 1970: 路径 (12, 11, 10, 9, 8, 7, 5), 选格 [0, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1970 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1970 fzero = vec₃ T₁ T₂ T₁
orth₆₅ₗ1970 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1970 c k) ⊗ (ω₆₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1970 fzero fzero = refl
orth₆₅ₗ1970 fzero (fsuc fzero) = refl
orth₆₅ₗ1970 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1970 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1970 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1970 = line-bound≡ B₆₅ A₆₅ₗ1970 9 refl

--   叶 1971: 路径 (12, 11, 10, 9, 8, 7, 6), 选格 [1, 5, 6], 直线, 基 A; 证书: 轨道 3（flatten, 9）
A₆₅ₗ1971 : Fin 1 → Fin 3 → Trit
A₆₅ₗ1971 fzero = vec₃ T₂ T₂ T₁
orth₆₅ₗ1971 : ∀ (c : Fin 1) (q : Fin 3) → sumFin (λ k → (A₆₅ₗ1971 c k) ⊗ (ω₆₅ (path-nth (((((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1971 fzero fzero = refl
orth₆₅ₗ1971 fzero (fsuc fzero) = refl
orth₆₅ₗ1971 fzero (fsuc (fsuc fzero)) = refl
hyp₆₅ₗ1971 : ∀ {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A₆₅ₗ1971 c k) ⊗ (T₆₅ k y z))) r → 9 ≤ r
hyp₆₅ₗ1971 = line-bound≡ B₆₅ A₆₅ₗ1971 9 refl

--   叶 1972: 路径 (12, 11, 10, 9, 8, 7, 7), 选格 [5, 6], 平面, 块 7; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1972 : Fin 2 → Fin 1
s₆₅ₗ1972 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1973: 路径 (12, 11, 10, 9, 8, 8), 选格 [4, 5], 平面, 块 8; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1973 : Fin 2 → Fin 1
s₆₅ₗ1973 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1974: 路径 (12, 11, 10, 9, 9), 选格 [3, 4], 平面, 块 9; 证书: 轨道 14（backtracking, 10）
--   格 → 编号: [0, 0]
s₆₅ₗ1974 : Fin 2 → Fin 1
s₆₅ₗ1974 = (λ { fzero → fzero ; (fsuc fzero) → fzero })

--   叶 1975: 路径 (12, 11, 10, 10), 选格 [2, 3], 平面, 块 10; 证书: 轨道 14（backtracking, 10）
orth₆₅ₗ1975 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₅ₚ10 c k) ⊗ (ω₆₅ (path-nth ((((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1975 fzero fzero = refl
orth₆₅ₗ1975 fzero (fsuc fzero) = refl
orth₆₅ₗ1975 (fsuc fzero) fzero = refl
orth₆₅ₗ1975 (fsuc fzero) (fsuc fzero) = refl

--   叶 1976: 路径 (12, 11, 11), 选格 [1, 2], 平面, 块 11; 证书: 轨道 14（backtracking, 10）
orth₆₅ₗ1976 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₅ₚ11 c k) ⊗ (ω₆₅ (path-nth (((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1976 fzero fzero = refl
orth₆₅ₗ1976 fzero (fsuc fzero) = refl
orth₆₅ₗ1976 (fsuc fzero) fzero = refl
orth₆₅ₗ1976 (fsuc fzero) (fsuc fzero) = refl

--   叶 1977: 路径 (12, 12), 选格 [0, 1], 平面, 块 12; 证书: 轨道 14（backtracking, 10）
orth₆₅ₗ1977 : ∀ (c : Fin 2) (q : Fin 2) → sumFin (λ k → (A₆₅ₚ12 c k) ⊗ (ω₆₅ (path-nth ((ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (tab₂ (fsuc fzero) fzero q)) k)) ≡ T₀
orth₆₅ₗ1977 fzero fzero = refl
orth₆₅ₗ1977 fzero (fsuc fzero) = refl
orth₆₅ₗ1977 (fsuc fzero) fzero = refl
orth₆₅ₗ1977 (fsuc fzero) (fsuc fzero) = refl

sub₆₅k₂t₀ : BT 13 12 3 ω₆₅ (Pos 3) (Out 3) T₆₅ (suc zero) (ε ▷ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))) (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))
sub₆₅k₂t₀ = upto (s≤s (s≤s (s≤s z≤n)))
    (leaf 2 2 A₆₅ₚ12 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₅ₗ1977 10 hyp₆₅ₚ12 ≤-refl
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₆₅ₚ11 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₅ₗ1976 10 hyp₆₅ₚ11 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (leaf 2 2 A₆₅ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₅ₗ1975 10 hyp₆₅ₚ10 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1974 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1973 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1972 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₆₅ₗ1971 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1971 9 hyp₆₅ₗ1971 ≤-refl
                    , leaf 1 3 A₆₅ₗ1970 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1970 9 hyp₆₅ₗ1970 ≤-refl
                    , leaf 1 3 A₆₅ₗ1969 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1969 9 hyp₆₅ₗ1969 ≤-refl
                    , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1968 (λ { fzero → refl }) ≤-refl)
                    , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1967 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1966 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1965 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1964 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1963 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₆₅ₗ1962 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1962 9 hyp₆₅ₗ1962 ≤-refl
                 , leaf 1 3 A₆₅ₗ1961 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1961 9 hyp₆₅ₗ1961 ≤-refl
                 , leaf 1 3 A₆₅ₗ1960 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1960 9 hyp₆₅ₗ1960 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1959 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1958 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1957 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1956 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1955 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1954 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1953 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1952 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1952 9 hyp₆₅ₗ1952 ≤-refl
                 , leaf 1 3 A₆₅ₗ1951 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1951 9 hyp₆₅ₗ1951 ≤-refl
                 , leaf 1 3 A₆₅ₗ1950 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1950 9 hyp₆₅ₗ1950 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1949 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1948 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1947 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1946 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1945 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1944 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1943 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1942 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1942 9 hyp₆₅ₗ1942 ≤-refl
                 , leaf 1 3 A₆₅ₗ1941 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1941 9 hyp₆₅ₗ1941 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1940 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1939 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1938 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1937 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1936 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1935 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1934 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1934 9 hyp₆₅ₗ1934 ≤-refl
              , leaf 1 3 A₆₅ₗ1933 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1933 9 hyp₆₅ₗ1933 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1932 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1931 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1930 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1929 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1928 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1927 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1926 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1925 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1924 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1924 9 hyp₆₅ₗ1924 ≤-refl
                 , leaf 1 3 A₆₅ₗ1923 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1923 9 hyp₆₅ₗ1923 ≤-refl
                 , leaf 1 3 A₆₅ₗ1922 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1922 9 hyp₆₅ₗ1922 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1921 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1920 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1919 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1918 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1917 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1916 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1915 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1915 9 hyp₆₅ₗ1915 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1914 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1913 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1913 9 hyp₆₅ₗ1913 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1912 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1911 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1910 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1909 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1908 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1907 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1906 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1906 9 hyp₆₅ₗ1906 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1905 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1904 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1903 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1902 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1901 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1900 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1899 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1898 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1898 9 hyp₆₅ₗ1898 ≤-refl
              , leaf 1 3 A₆₅ₗ1897 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1897 9 hyp₆₅ₗ1897 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1896 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1895 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1894 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1893 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1892 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1891 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1890 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1889 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1888 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1887 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1886 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1885 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1884 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1883 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1882 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1881 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1880 (λ { fzero → refl }) ≤-refl)
                    , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1879 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1878 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1877 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1876 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1875 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1874 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1873 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1872 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1871 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1870 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1869 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1868 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1867 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1866 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1865 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1864 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1863 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1862 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1861 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1860 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1859 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1858 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1857 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1856 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1855 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1854 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1853 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1852 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1851 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1850 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1849 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1848 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1847 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1846 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1845 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1844 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1843 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1842 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1841 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1840 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1839 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1838 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1837 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1836 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1835 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1834 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1833 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1832 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1831 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1830 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1829 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1828 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1827 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1826 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1825 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1825 9 hyp₆₅ₗ1825 ≤-refl
                 , leaf 1 3 A₆₅ₗ1824 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1824 9 hyp₆₅ₗ1824 ≤-refl
                 , leaf 1 3 A₆₅ₗ1823 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1823 9 hyp₆₅ₗ1823 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1822 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1821 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1820 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1819 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1818 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1817 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1816 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1815 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , leaf 1 3 A₆₅ₗ1814 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1814 9 hyp₆₅ₗ1814 ≤-refl
                    , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1813 (λ { fzero → refl }) ≤-refl)
                    , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1812 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1811 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1810 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1809 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1808 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , leaf 1 3 A₆₅ₗ1807 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1807 9 hyp₆₅ₗ1807 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1806 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1805 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1804 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1803 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1802 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1801 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1800 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1799 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1799 9 hyp₆₅ₗ1799 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1798 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1797 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1796 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1795 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1794 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1793 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1792 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1792 9 hyp₆₅ₗ1792 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1791 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1790 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1789 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1788 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1787 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1786 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1785 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1784 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1784 9 hyp₆₅ₗ1784 ≤-refl
              , leaf 1 3 A₆₅ₗ1783 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1783 9 hyp₆₅ₗ1783 ≤-refl
              , leaf 1 3 A₆₅ₗ1782 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1782 9 hyp₆₅ₗ1782 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1781 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1780 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1779 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1778 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1777 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1776 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1775 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1774 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1773 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1773 9 hyp₆₅ₗ1773 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1772 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1771 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1770 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1769 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1768 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1767 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1766 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1766 9 hyp₆₅ₗ1766 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1765 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1764 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1763 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1762 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1761 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1760 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1759 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1758 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1758 9 hyp₆₅ₗ1758 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1757 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1756 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1755 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1754 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1753 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1752 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1751 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1751 9 hyp₆₅ₗ1751 ≤-refl
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1750 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1749 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1748 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1747 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1746 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1745 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1744 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1743 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1742 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1742 9 hyp₆₅ₗ1742 ≤-refl
              , leaf 1 3 A₆₅ₗ1741 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1741 9 hyp₆₅ₗ1741 ≤-refl
              , leaf 1 3 A₆₅ₗ1740 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1740 9 hyp₆₅ₗ1740 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1739 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1738 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1737 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1736 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1735 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1734 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1733 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1732 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1731 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1731 9 hyp₆₅ₗ1731 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1730 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1729 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1728 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1727 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1726 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1725 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1724 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1724 9 hyp₆₅ₗ1724 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1723 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1722 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1721 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1720 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1719 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1718 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1717 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1716 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1716 9 hyp₆₅ₗ1716 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1715 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1714 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1713 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1712 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1711 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1710 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1709 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1709 9 hyp₆₅ₗ1709 ≤-refl
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1708 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1707 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1706 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1705 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1704 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1703 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1702 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₆₅ₗ1701 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1701 9 hyp₆₅ₗ1701 ≤-refl
           , leaf 1 3 A₆₅ₗ1700 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1700 9 hyp₆₅ₗ1700 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1699 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1698 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1697 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1696 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1695 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1694 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1693 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1692 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1691 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1690 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1689 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1688 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1687 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1686 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1685 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1684 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1683 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1682 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1681 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1680 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1679 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1678 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1677 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1676 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1675 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1674 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1673 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1672 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1671 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1670 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1669 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1668 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1667 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1666 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1665 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1664 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1663 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1662 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1661 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1660 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1659 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1658 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1657 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1656 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1655 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1654 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1653 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1652 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1651 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1650 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1649 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1648 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1647 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1646 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1645 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1644 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1643 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1642 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1641 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1640 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1639 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1638 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1637 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1636 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1635 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1634 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1633 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1632 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (leaf 2 2 A₆₅ₚ10 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) orth₆₅ₗ1631 10 hyp₆₅ₚ10 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1630 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1629 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1628 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1627 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1627 9 hyp₆₅ₗ1627 ≤-refl
                 , leaf 1 3 A₆₅ₗ1626 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1626 9 hyp₆₅ₗ1626 ≤-refl
                 , leaf 1 3 A₆₅ₗ1625 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1625 9 hyp₆₅ₗ1625 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1624 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1623 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1622 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1621 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1620 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1619 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1618 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1618 9 hyp₆₅ₗ1618 ≤-refl
              , leaf 1 3 A₆₅ₗ1617 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1617 9 hyp₆₅ₗ1617 ≤-refl
              , leaf 1 3 A₆₅ₗ1616 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1616 9 hyp₆₅ₗ1616 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1615 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1614 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1613 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1612 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1611 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1610 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1609 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1608 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1607 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1607 9 hyp₆₅ₗ1607 ≤-refl
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1606 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                    , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1605 (λ { fzero → refl }) ≤-refl)
                    , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1604 (λ { fzero → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1603 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                          , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))))
                               ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1602 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                               )
                            )
                         )
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1601 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1600 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1599 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1598 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1597 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1596 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1595 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1594 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1593 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1593 9 hyp₆₅ₗ1593 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1592 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1591 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1590 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1589 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1588 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1587 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1586 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1585 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1584 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1583 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1582 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1581 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1580 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1579 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1578 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1578 9 hyp₆₅ₗ1578 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1577 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1576 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1575 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1574 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1573 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1572 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1571 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1570 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1569 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1568 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1567 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1566 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1565 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1564 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1564 9 hyp₆₅ₗ1564 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1563 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1562 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1561 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1560 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1559 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1558 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1557 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1556 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1555 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1554 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1553 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1552 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1551 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1550 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1549 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1548 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1548 9 hyp₆₅ₗ1548 ≤-refl
              , leaf 1 3 A₆₅ₗ1547 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1547 9 hyp₆₅ₗ1547 ≤-refl
              , leaf 1 3 A₆₅ₗ1546 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1546 9 hyp₆₅ₗ1546 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1545 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1544 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1543 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1542 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1541 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1540 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1539 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1539 9 hyp₆₅ₗ1539 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1538 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1537 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1537 9 hyp₆₅ₗ1537 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1536 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1535 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1534 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1533 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1532 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1531 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1530 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1530 9 hyp₆₅ₗ1530 ≤-refl
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1529 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1528 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1527 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1526 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1525 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1524 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1523 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1522 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1521 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1521 9 hyp₆₅ₗ1521 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1520 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1519 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1518 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1517 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1516 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1515 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1514 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1513 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1512 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1511 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1510 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1509 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1508 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1507 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1507 9 hyp₆₅ₗ1507 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1506 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1505 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1504 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1503 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1502 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1501 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1500 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1499 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1498 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1497 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1496 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1495 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1494 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1493 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1492 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1491 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1490 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1489 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1488 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1487 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1486 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1485 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1484 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1483 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1482 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1481 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1480 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1479 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1478 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1477 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1476 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1475 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1474 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1473 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1472 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1471 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1470 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1469 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1468 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1467 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1466 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1465 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1464 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1463 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1462 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1461 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1460 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1459 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1458 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1457 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1456 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1455 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1454 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1453 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1452 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1451 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1450 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1449 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1448 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1447 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1446 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1445 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1444 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1443 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1442 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1441 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1440 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1439 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ9 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1438 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1437 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1436 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1435 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1434 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1434 9 hyp₆₅ₗ1434 ≤-refl
                 , leaf 1 3 A₆₅ₗ1433 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1433 9 hyp₆₅ₗ1433 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1432 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1431 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1430 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1429 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1428 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1427 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1426 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1426 9 hyp₆₅ₗ1426 ≤-refl
              , leaf 1 3 A₆₅ₗ1425 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1425 9 hyp₆₅ₗ1425 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1424 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1423 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1422 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1421 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1420 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1419 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1418 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1417 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , leaf 1 3 A₆₅ₗ1416 (tab₃ (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1416 9 hyp₆₅ₗ1416 ≤-refl
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1415 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1414 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1413 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1412 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1411 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1410 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , leaf 1 3 A₆₅ₗ1409 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1409 9 hyp₆₅ₗ1409 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1408 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1407 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1406 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1405 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1404 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1403 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1402 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1401 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1401 9 hyp₆₅ₗ1401 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1400 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1399 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1398 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1397 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1396 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1395 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1394 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1394 9 hyp₆₅ₗ1394 ≤-refl
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1393 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1392 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1391 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1390 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1389 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1388 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1387 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1386 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1385 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1385 9 hyp₆₅ₗ1385 ≤-refl
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1384 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1383 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1382 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1381 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1380 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1379 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1378 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1377 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1376 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1375 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1374 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1373 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1372 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1371 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1371 9 hyp₆₅ₗ1371 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1370 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1369 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1368 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1367 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1366 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1365 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1364 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1363 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1362 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1361 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1360 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1359 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1358 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1357 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1356 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1355 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
                 , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1354 (λ { fzero → refl }) ≤-refl)
                 , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1353 (λ { fzero → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1352 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                       , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))
                            ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1351 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                            )
                         )
                      )
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1350 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1349 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1348 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1347 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1346 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1345 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1344 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1343 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1342 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1341 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1340 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1339 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1338 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1337 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1336 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1335 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1334 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1333 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1332 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1331 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1330 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1329 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1328 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1327 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1326 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1325 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1324 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1323 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1322 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1321 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1320 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1319 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1318 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1317 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1316 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1315 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1314 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1313 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1312 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1311 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1310 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1309 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1308 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1307 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1306 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1305 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1304 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1303 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ8 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1302 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1301 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1300 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1299 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1299 9 hyp₆₅ₗ1299 ≤-refl
              , leaf 1 3 A₆₅ₗ1298 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1298 9 hyp₆₅ₗ1298 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1297 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1296 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1295 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1294 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1293 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1292 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1291 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1291 9 hyp₆₅ₗ1291 ≤-refl
           , leaf 1 3 A₆₅ₗ1290 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1290 9 hyp₆₅ₗ1290 ≤-refl
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1289 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1288 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1287 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1286 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1285 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1284 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1283 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1282 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , leaf 1 3 A₆₅ₗ1281 (tab₃ (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero) (tab₃-inj (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1281 9 hyp₆₅ₗ1281 ≤-refl
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1280 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1279 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1278 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1277 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1276 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1275 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , leaf 1 3 A₆₅ₗ1274 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1274 9 hyp₆₅ₗ1274 ≤-refl
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1273 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1272 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1271 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1270 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1269 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1268 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1267 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₆₅ₗ1266 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1266 9 hyp₆₅ₗ1266 ≤-refl
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1265 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1264 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1263 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1262 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1261 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1260 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₆₅ₗ1259 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1259 9 hyp₆₅ₗ1259 ≤-refl
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1258 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1257 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1256 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1255 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1254 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1253 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ7 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1252 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1251 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , leaf 1 3 A₆₅ₗ1250 (tab₃ (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero) (tab₃-inj (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1250 9 hyp₆₅ₗ1250 ≤-refl
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1249 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1248 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1247 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1246 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1245 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1244 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1243 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1242 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1241 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1240 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1239 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1238 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1237 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , leaf 1 3 A₆₅ₗ1236 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) orth₆₅ₗ1236 9 hyp₆₅ₗ1236 ≤-refl
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1235 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1234 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1233 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1232 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1231 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1230 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1229 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1228 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1227 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1226 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1225 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1224 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1223 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ6 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1222 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1221 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1220 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
              , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1219 (λ { fzero → refl }) ≤-refl)
              , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1218 (λ { fzero → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1217 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                    , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))))
                         ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1216 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                         )
                      )
                   )
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1215 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1214 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1213 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1212 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1211 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1210 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1209 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1208 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1207 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1206 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1205 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1204 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1203 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1202 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1201 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1200 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1199 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1198 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1197 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1196 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1195 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ5 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1194 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1193 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
           , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1192 (λ { fzero → refl }) ≤-refl)
           , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1191 (λ { fzero → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1190 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                 , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))
                      ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1189 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                      )
                   )
                )
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1188 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1187 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1186 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1185 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1184 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1183 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1182 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1181 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       ((lf₆₅ₚ4 (tab₂ (fsuc fzero) fzero) (tab₂-inj (fsuc fzero) fzero (λ ())) s₆₅ₗ1180 (λ { fzero → refl ; (fsuc fzero) → refl }) ≤-refl)
        , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1179 (λ { fzero → refl }) ≤-refl)
        , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1178 (λ { fzero → refl }) ≤-refl)
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1177 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
              , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                   ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1176 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                   )
                )
             )
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1175 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1174 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , (lf₆₅ₚ3 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1173 (λ { fzero → refl }) ≤-refl)
     , (lf₆₅ₚ2 (tab₁ fzero) (tab₁-inj fzero) s₆₅ₗ1172 (λ { fzero → refl }) ≤-refl)
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ1 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1171 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
           , upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))
                ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1170 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
                )
             )
          )
        , upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          (upto (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
             ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1169 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
             )
          )
       )
     , upto (s≤s (s≤s (s≤s (s≤s z≤n))))
       (upto (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
          ((lf₆₅ₚ0 (tab₃ (fsuc (fsuc fzero)) (fsuc fzero) fzero) (tab₃-inj (fsuc (fsuc fzero)) (fsuc fzero) fzero (λ ()) (λ ()) (λ ())) s₆₅ₗ1168 (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc fzero)) → refl }) ≤-refl)
          )
       )
    )

