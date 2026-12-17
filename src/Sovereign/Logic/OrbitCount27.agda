{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.OrbitCount27
-- 与 27 状态上下文相关的有限计数（不是「27 状态机轨道」）。
-- **本模块里只有第 1 项是枚举计数，第 2–4 项都是闭式 / 算术式的值**，读数时不要混同：
--   1. noEigCount ≡ 3456 —— 枚举计数：对全部 3⁹ = 19,683 个 3×3 GF(3) 矩阵逐个求和
--      （判据 det(M − rI) ≠ 0，r = 0,1,2），没有 F₃ 特征值的恰 3,456 个；
--   2. GL3 ≡ 11232 —— 算术式 (3³−1)(3³−3)(3³−9) 的值。**不是**对可逆矩阵的计数；
--      可逆矩阵的枚举计数是 Logic.MatrixEnum27.invCount（那里另证 invCount ≡ GL3）；
--   3. totalPlanes ≡ 8069620 —— 高斯二项式 [9 choose 2]₃ 公式式的值。**不是**对 2 维子空间的计数；
--   4. badPlanes ≡ 808704 —— 算术式 GL3 * 3456 / 48 的值。**不是**「全可逆平面共 808,704 个」这条
--      计数定理：那个数出自台账 PROVEN §二十三 实测事实 4，Python 全枚举核对在
--      engineering/kernel_checks/probe-27-bridge/probe_bridge.py。计数定理本身在 Logic.PlaneBij27
--      （2026-12-17：canon-plane-bij 把全可逆平面按 SamePlane 分类、与规范坐标 (k , Y) 一一对应，
--      canon-count 数出规范坐标的个数 = 144 × 5,616 = 808,704）；本模块的算术式与它只是数值相同，
--      两条路线之间的结构对应没有证。
-- 这些对象是 F₃⁹ / M₃(F₃) 上的量（wang_capacity_probe.py 的 no_eigenvalue_count / plane_structure），
-- **不是** 27 状态机的轨道数；本模块不声称 736 轨道或 808,704 坏平面与 27 状态机等价
-- （27 状态机在自身转移下的轨道数是 1，见 Logic.Reach27.reach27-all）。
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
-- 2. 三个算术式（闭式公式的值；不是枚举计数，见头注 2–4）
--------------------------------------------------------------------------------

-- 闭式 |GL₃(F₃)| = (3³−1)(3³−3)(3³−9)。
GL3 : ℕ
GL3 = (3 ^ 3 ∸ 1) * (3 ^ 3 ∸ 3) * (3 ^ 3 ∸ 9)

GL3-11232 : GL3 ≡ 11232
GL3-11232 = refl

-- 高斯二项式 [9 choose 2]₃ = ((3⁹−1)(3⁸−1))/((3²−1)(3−1)) 的值。
totalPlanes : ℕ
totalPlanes = ((3 ^ 9 ∸ 1) * (3 ^ 8 ∸ 1)) / ((3 ^ 2 ∸ 1) * (3 ∸ 1))

totalPlanes-8069620 : totalPlanes ≡ 8069620
totalPlanes-8069620 = refl

-- 台账里的算式：11232 × 3456 ÷ 48（每个全可逆平面 48 组有序基）。
-- 这只是算术；「全可逆平面共 808,704 个」的计数论证不在本模块（见头注第 4 项）。
badPlanes : ℕ
badPlanes = GL3 * 3456 / 48

badPlanes-808704 : badPlanes ≡ 808704
badPlanes-808704 = refl

-- 交叉乘法核对（无除法）：11232 * 3456 = 48 * 808704（算术恒等式，不是计数定理）。
badPlanes-cross : GL3 * 3456 ≡ 48 * 808704
badPlanes-cross = refl
