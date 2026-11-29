{-# OPTIONS --rewriting --guardedness #-}

-- | Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3
-- M50: 直线上的张量至少 3·rk 项 —— M39 的 ★ SL-sum-rank 在 Fin 1 上的读法（2026-11-29 登记; 立项书 F-T8a）。
--
-- 数学背景
--   把 ⟨3,3,3⟩ 限制到一条直线 ⟨M⟩ ⊆ Mat₃ 上, 张量是 x ↦ SL (M x) : 只有 c = 0 一个基向量, 所以就是切片 SL M。
--   M39 证过: SL A 若有 m 项分解（Σ_i sb i y ⊗ sc i z）, 则 3·rk(A) ≤ m。Fin 1 上的 r 项分解给出 SL M 的 r 项分解
--   （第一因子在 c = 0 处取值, 再乘进第二因子）, 所以直线上的张量至少 3·rk(M) 项。
--   证书里直线的三个轨道（界 3、6、9）就是 rk(M) = 1、2、3。本件不依赖直线的具体坐标, 所以回溯树的任何直线叶子都能直接用,
--   不需要群作用搬运。
--
-- 本件给出的（内核定理）
--   · ★ line-bound: Fin 1 上、基为 A、矩阵 M = par B (A 0) 的张量至少 3·rk(M) 项;
--   · ★ line-bound≡: 同上, 写成「q ≡ 3·rk(M) ⟹ q ≤ r」, 给实例用（q 是闭项时 h 取 refl）。
--
-- 诚实边界
--   · 只是下界; 直线上的真实秩是否恰为 3·rk(M) 这里不问。
--   · 不改进任何数字。
--
-- 复用（先查后写）: SL-sum-rank(Matrix3SliceRankGF3, M39) / RankF·rankF(Matrix3RankGF3, M33) /
--   SliceSum·par·TB(Matrix3SubspaceGF3, M38) / SL(Matrix3HyperplaneGF3, M36) / Mat₃(Matrix3DetGF3) /
--   RankLE(TensorRankIndexGF3, M22) / ix·TB-ix(TensorRankLeafGF3, M45) / sumFin·sumFin-cong(GF3LaplacianN) /
--   ⊗-assoc(Base.Trit) / ≤-trans·≤-reflexive(stdlib Data.Nat.Properties)。
--
-- 0 postulate / 0 REWRITE 规则 / 0 洞
module Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3 where

open import Data.Nat using (ℕ; _≤_; _*_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Fin using (Fin) renaming (zero to fzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)

open import Sovereign.Base.Trit using (Trit; _⊗_; ⊗-assoc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin; sumFin-cong)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SubspaceGF3 using (par; TB; SliceSum)
open import Sovereign.Algebra.LinearAlgebra.Matrix3RankGF3 using (RankF; rankF)
open import Sovereign.Algebra.LinearAlgebra.Matrix3SliceRankGF3 using (SL-sum-rank)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeafGF3 using (ix; TB-ix)
open RankLE using (ra; rb; rc; rank-eq)
open RankF using (rk)

--------------------------------------------------------------------------------
-- §1 直线上的下界
--------------------------------------------------------------------------------

-- ★ 直线 ⟨M⟩ 上的张量至少 3·rk(M) 项。张量写在 Fin 1 上: 第 c 个基向量是 A c 的线性组合, M = par B (A fzero)
line-bound : ∀ {d} (B : Fin d → Mat₃) (A : Fin 1 → Fin d → Trit) {r : ℕ} →
  RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A c k) ⊗ (ix B k y z))) r →
  (3 * (rk (rankF (par B (A fzero))))) ≤ r
line-bound {d} B A {r} ρ = SL-sum-rank {A = par B (A fzero)} {m = r} (record { sb = λ i y → (ra ρ i fzero) ⊗ (rb ρ i y) ; sc = rc ρ ; slice-eq = prf })
  where
  -- SL M 就是张量在 c = 0 处的值, 再按分解展开, 把第一因子乘进第二因子
  prf : ∀ y z → (SL (par B (A fzero)) y z) ≡ sumFin (λ i → ((ra ρ i fzero) ⊗ (rb ρ i y)) ⊗ (rc ρ i z))
  prf y z =
    trans (TB-ix B (A fzero) y z)
          (trans (sym (rank-eq ρ fzero y z))
                 (sumFin-cong (λ i → sym (⊗-assoc (ra ρ i fzero) (rb ρ i y) (rc ρ i z)))))

-- ★ 写成实例方便用的形状: q ≡ 3·rk(M) ⟹ 任何分解至少 q 项
line-bound≡ : ∀ {d} (B : Fin d → Mat₃) (A : Fin 1 → Fin d → Trit) (q : ℕ) →
  (q ≡ (3 * (rk (rankF (par B (A fzero)))))) → ∀ {r : ℕ} →
  RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (A c k) ⊗ (ix B k y z))) r → q ≤ r
line-bound≡ B A q h ρ = ≤-trans (≤-reflexive h) (line-bound B A ρ)
