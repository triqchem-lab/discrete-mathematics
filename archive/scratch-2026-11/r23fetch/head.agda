{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3
-- M17: 3×3 矩阵乘法张量 ⟨3,3,3⟩ 在 GF(3) 上的 23 项秩分解（Laderman 1976 的 23 门方案）
--
-- 数学背景
--   M16-A 的秩分解谓词 RankLE₃ 在 n = 2 处的见证是 Strassen 七门（M13 接桥）。
--   本件把它推到下一个尺寸 n = 3: 尺寸 3^3 = 27 的结构常数张量有一个 23 项分解
--   （Laderman 1976; 系数全 ∈ {-1,0,1}, 故 ℤ 恒等式 ⟹ 任意交换环, GF(3) 是实例）。
--   证书来源: GitHub `RakTikoo/matmul-333-tensor-rank` 的机器可读件（2026-11-26 经代理取回,
--   oracle 先在 ℤ 与 GF(3) 上逐点核验 729/729, 再由本件发射给 Agda 内核裁决）。
--
--   「指数 < p/q」的有限形态是 Saving₃ p q（TensorRankUpperGF3, 镜像 Lean
--   `FieldExtension.lean:72 exponent_lt_iff_rank` 取 (1,1,1) 形状）。于是:
--     ★ laderman-saving: p/q ≥ 20/7 时有严格节省（n = 3^(7q), r = 23^(7q)）;
--     ★ laderman-not-below: 6p < 17q 时 23^q < 3^p 不可能 —— (3,23) 这个见证
--       从不越过 (2,7) 见证已给的 17/6 那条线（数值内核: 3^17 ≤ 23^6）。
--
-- 内容
--   §1 表（oracle 发射）: raL / rbL / rcL —— 23 门 × 9 位置 = 621 条子句
--   §2 rank-eqL（oracle 发射）: 9×9×9 = 729 条 refl（sumFin{23} 按字面指数逐层归约）
--   §3 ★ rank-laderman : RankLE₃ 3 23; 配展平下界 rank-lower-laderman : 3 * 3 ≤ 23
--   §4 证书数值与 ★ laderman-saving / ★ laderman-not-below
--   §5 与 Strassen 的张量积: rank-mixed : RankLE₃ 6 161
--
-- 诚实边界
--   · 这是**上界见证**（秩 ≤ 23）, 不是「秩恰为 23」。n = 3 的库内下界只有展平 r ≥ 9;
--     「rank(⟨3,3,3⟩) ≤ 22 是否成立」是公开问题（[阅读层·未验证] 文献状态）,
--     本件 23 门经 oracle 核验为**删除封闭**: 23 个秩一贡献在 GF(3) 上线性无关,
--     丢任何一门都不再是分解（oracle 判据 6, 纯机器可核; 库内无对应定理）。
--   · (3,23) 的节省比值 20/7 ≈ 2.857 **不改进** (2,7) 的 17/6 ≈ 2.833。
--     尺寸 3 上要进入 9/4 与 17/6 之间的空档需 r ≤ 21（oracle 判据 7: 21^5 < 3^14
--     且 6·14 = 84 < 85 = 17·5; r=22 也可, 首个 (p,q) = (31,11), 31/11 ≈ 2.818）。
--   · 证书来自第三方仓库; 但数值真实性由两层独立核验: Python oracle（ℤ + GF(3) 逐点）
--     与 TriRV 三进制 VM（engineering/trirv/laderman23_gf3.c）, 内核裁决在本件 §2。
--
-- 先算后验: engineering/oracle_rank3_witness_gf3.py（判据 1–9, 含负控制 207/207 全转红）
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLadermanGF3 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
  using (≤-trans; ≤-reflexive; m≤m+n; <-irrefl; ≤-<-trans; <-≤-trans; <⇒≤
       ; *-comm; *-assoc; *-monoˡ-≤; ^-*-assoc; ^-monoˡ-≤)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3
  using (RankLE₃; mm; Pos; Out; rank-strassen)
open import Sovereign.Algebra.LinearAlgebra.TensorRankFlattenGF3 using (rank-lower)
open import Sovereign.Algebra.LinearAlgebra.TensorRankPowGF3
  using (rank-mul; rank-pow)
open import Sovereign.Algebra.LinearAlgebra.TensorRankUpperGF3
  using (Saving₃; pow-base-<; pow-exp-mono)

--------------------------------------------------------------------------------
-- §1. 表（oracle 发射）
--------------------------------------------------------------------------------

