{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.OrbitCount27
-- 与 27 状态上下文相关的两个有限计数（不是「27 状态机轨道」）：
--   1. 全枚举 3⁹ = 19,683 个 3×3 GF(3) 矩阵中，没有 F₃ 特征值的矩阵恰 3,456 个；
--   2. 由该计数得到的「8 个非零元素全可逆的平面」计数：
--        11232 * 3456 / 48 ≡ 808704
--      以及平面总数 [9 choose 2]₃ = 8069620。
-- 这两个数是 F₃⁹ 子空间 / 矩阵空间的群作用计数（wang_capacity_probe.py 的
-- no_eigenvalue_count / plane_structure），**不是** 27 状态机的轨道数；
-- 本模块不声称 736 轨道或 808,704 坏平面与 27 状态机等价。
-- 复用 Matrix3DetGF3.det₃、HammingMetric.bool→ℕ、TensorRankCircuitGF3.sumℕ。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.OrbitCount27 where

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _^_; _∸_)
open import Data.Nat.DivMod using (_/_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; negate; fin3ToTrit)
open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (sumℕ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃)

--------------------------------------------------------------------------------
-- 1. 没有 F₃ 特征值的 3×3 矩阵计数 = 3456
--------------------------------------------------------------------------------

nzB : Trit → Bool
nzB T₀ = false
nzB T₁ = true
nzB T₂ = true

mk : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Mat₃
mk a b c d e f g h i fzero fzero = a
mk a b c d e f g h i fzero (fsuc fzero) = b
mk a b c d e f g h i fzero (fsuc (fsuc fzero)) = c
mk a b c d e f g h i (fsuc fzero) fzero = d
mk a b c d e f g h i (fsuc fzero) (fsuc fzero) = e
mk a b c d e f g h i (fsuc fzero) (fsuc (fsuc fzero)) = f
mk a b c d e f g h i (fsuc (fsuc fzero)) fzero = g
mk a b c d e f g h i (fsuc (fsuc fzero)) (fsuc fzero) = h
mk a b c d e f g h i (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = i

-- 没有 F₃ 特征值：det(M − xI) ≠ 0 对 x = 0,1,2 全成立。
noEig : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
noEig a b c d e f g h i =
  (nzB (det₃ (mk (a ⊕ T₂) b c d (e ⊕ T₂) f g h (i ⊕ T₂))) ∧
   nzB (det₃ (mk (a ⊕ T₁) b c d (e ⊕ T₁) f g h (i ⊕ T₁)))) ∧
  nzB (det₃ (mk a b c d e f g h i))

noEigCount : ℕ
noEigCount =
  sumℕ {3} (λ a → sumℕ {3} (λ b → sumℕ {3} (λ c →
  sumℕ {3} (λ d → sumℕ {3} (λ e → sumℕ {3} (λ f →
  sumℕ {3} (λ g → sumℕ {3} (λ h → sumℕ {3} (λ i →
    bool→ℕ (noEig (fin3ToTrit a) (fin3ToTrit b) (fin3ToTrit c)
                  (fin3ToTrit d) (fin3ToTrit e) (fin3ToTrit f)
                  (fin3ToTrit g) (fin3ToTrit h) (fin3ToTrit i)))))))))))

-- 内核逐项归约：全 3⁹ = 19,683 个矩阵中恰 3,456 个。
noEigCount-3456 : noEigCount ≡ 3456
noEigCount-3456 = refl

--------------------------------------------------------------------------------
-- 2. |GL₃(F₃)| 与平面计数
--------------------------------------------------------------------------------

GL3 : ℕ
GL3 = (3 ^ 3 ∸ 1) * (3 ^ 3 ∸ 3) * (3 ^ 3 ∸ 9)

GL3-11232 : GL3 ≡ 11232
GL3-11232 = refl

-- 全部 2 维子空间数 [9 choose 2]₃ = ((3⁹−1)(3⁸−1))/((3²−1)(3−1))。
totalPlanes : ℕ
totalPlanes = ((3 ^ 9 ∸ 1) * (3 ^ 8 ∸ 1)) / ((3 ^ 2 ∸ 1) * (3 ∸ 1))

totalPlanes-8069620 : totalPlanes ≡ 8069620
totalPlanes-8069620 = refl

-- 每个这样的平面有 48 组有序基；由两种数法一致的计数：
badPlanes : ℕ
badPlanes = GL3 * 3456 / 48

badPlanes-808704 : badPlanes ≡ 808704
badPlanes-808704 = refl

-- 交叉乘法核对（无除法）：11232 * 3456 = 48 * 808704。
badPlanes-cross : GL3 * 3456 ≡ 48 * 808704
badPlanes-cross = refl
