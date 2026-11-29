{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3
-- M40: F27 的容量 —— 一个 3 维、非零元全可逆的子空间（2026-11-28 登记）。
--
-- 数学背景
--   立项书「F-T7 的前置分析」: 初等机制 E(V) = dim V + 3·minrank(V) − 1 在全空间之外的极大值 11,
--   由「非零元全可逆的 3 维子空间」取到（3 + 9 − 1）。本件取 F27 = span{I, N, N²},
--   N 是 x³ + 2x + 2 的友矩阵（GF(3) 上不可约: 三个元素都不是根）。F27 的 26 个非零元全部可逆
--   （★ F27-det: 27 个 (x, y, z) 逐个算, 不用不可约性）。
--   M38 的 ★★ cap-sub 取 V = F27、W = F27^⊥, 配 M39 的 ★★ SL-det≥9（n = 8）:
--     首因子落在 W 里的项数 N 满足 N + 11 ≤ r（★★ F27-cap）。
--   这是余维 3 的子空间上的容量不等式; 初等机制在全空间（M37）与这里都到 11。
--
-- 本件给出的（都是内核定理, 名字逐条可查）
--   · §1 N₃ / N²₃ / F27、par-pick、par-val、par-read、tri₀ / tri₁ / tri₂、F27-inj、par-val-zero、
--     ★ F27-det、F27-det-par、H₈;
--   · §2 w（W 的六个生成元）、orth、e₁ / e₂ / e₃、W-eq、W-eq?、W-eq→span;
--   · §3 ★★ F27-cap、F27-cap⊥。
--
-- 诚实边界
--   · 不改进内核下界数字（全空间仍是 11）。对 Laderman 分解只读出 N ≤ 12; 实测它的 23 个首因子里只有 1 个落在 W 里。
--   · 证书在低维子空间上给更高的界（立项书: 余维 2 是 15）, 这里只到 11 [未验证·路线推测: 这个 3 维轨道的证书数值
--     我没有核对; 核对动作 = 用 engineering/wang_f3ext 的查表件查 dim 3 全可逆轨道]。
--   · W 由三条线性方程 W-eq 定义; 「W-eq 恰好 = 与 I、N、N² 正交」只做了数值核对（729 个矩阵全部正交）, 没有进内核
--     [直觉·未验证: 缺 dot₃ 的读法引理]。定理 F27-cap 只用到 orth（w 与 F27 正交）与 W-eq→span, 不用到这个等价。
--   · 「26 个非零元全可逆」是 27 条逐个算的, 不是由不可约性推的。
--
-- 复用（先查后写）: I₃·det₃·det₃-ext(Matrix3DetGF3, M29) / at₃·dot₃(Matrix3HyperplaneGF3, M36) /
--   SliceSum·NonZero·par·cap-sub(Matrix3SubspaceGF3, M38) / SL-det≥9·sumFin-sum₃·⊕-absorb(Matrix3SliceRankGF3, M39) /
--   inSpan·yesCnt(TensorRankCapacityGF3, M25) / RankLE(TensorRankIndexGF3, M22) / Pos·Out·mm(TensorRankGF3, M16) /
--   δc(GF3Dim) / sumFin(GF3LaplacianN) / _≟ₜ_·TritSolver(RingTheory/TritStdlibRing) /
--   ⊕-identityʳ·⊗-identityʳ·⊗-zeroʳ(Base/Trit) / <⇒≱·≤-refl·≤-trans(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 where

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <⇒≱)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; trans; sym; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; ⊕-identityʳ; ⊗-identityʳ; ⊗-zeroʳ)
open import Sovereign.Algebra.RingTheory.TritStdlibRing using (module TritSolver; _≟ₜ_)
open TritSolver using (_:=_; _:+_; _:*_; :-_) renaming (con to conₜ)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out; mm)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCapacityGF3 using (inSpan; yesCnt)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃; det₃; det₃-ext)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (at₃; dot₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (SliceSum; NonZero; par; cap-sub)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (SL-det≥9; sumFin-sum₃; ⊕-absorb)

open RankLE using (ra)
