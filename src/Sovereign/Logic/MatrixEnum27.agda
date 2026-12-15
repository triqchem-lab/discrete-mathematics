{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.MatrixEnum27
-- M₃(F₃) 上的两个枚举计数：都是对全部 3⁹ / 3⁸ 个矩阵逐个求和、由内核归约得到的数，不是闭式公式。
--   1. ★ invCount      : 可逆 3×3 矩阵的个数 ≡ 11232，且 ≡ OrbitCount27.GL3（闭式 (3³−1)(3³−3)(3³−9)）；
--   2. ★ planeRepCount : 过单位阵的全可逆平面的规范代表元个数 ≡ 576。
--
-- 数学背景
--   span{I, N}（N ∉ F₃·I）的 8 个非零元全可逆时叫全可逆平面。补空间 C = {N : N₁₁ = 0} 与 F₃·I 直和，
--   每个过 I 的 2 维子空间对应 C \ {0} 里的一条直线；取「其余 8 个坐标里首个非零分量为 1」的元素
--   作规范代表元（每条直线恰一个）。本件数的是满足该判据、且 span{I, N} 全可逆的 N。
--   台账（PROVEN §二十三 实测事实 4）：过任一可逆矩阵的全可逆平面都是 576 个，全部共
--   808,704 个 = 11232 × 576 ÷ 8。
--
-- 诚实边界（证到哪一步）
--   ✓ 内核：invCount ≡ 11232 ≡ GL3；planeRepCount ≡ 576；11232 × 576 ≡ 8 × 808704（算术）。
--   ✗ 未进内核，只有 Python 核对（engineering/kernel_checks/probe-27-bridge/probe_bridge.py）：
--       ① 「规范代表元 ↔ 过 I 的 2 维子空间」的一一对应（B5 / B2b，全枚举）；
--       ② 「过任一可逆矩阵 A 的全可逆平面数都等于过 I 的」（A6，**只是抽样**：123 个可逆矩阵；
--          全查要 11232 × 3280 × 8 次行列式）；
--       ③ 双重计数「Σ_A (过 A 的全可逆平面数) = Σ_K (K 里的可逆矩阵数) = 8 × 平面总数」
--          （A5 / A7：三种数法的算术一致，有序基只抽了 6 个平面）；
--       ④ span{I,N} 全可逆 ⟺ N 没有 F₃ 特征值（B2，全枚举）。
--     所以本件**不**声称「全可逆平面共 808,704 个」已在内核里；OrbitCount27.badPlanes 也只是算术式。
-- 复用：OrbitCount27（mk / nzB / GL3）、Matrix3DetGF3.det₃、TensorRankCircuitGF3.sumℕ、
--       HammingMetric.bool→ℕ、Base.Trit.fin3ToTrit。
-- 0 postulate / 0 hole / 0 REWRITE 规则。
module Sovereign.Logic.MatrixEnum27 where

open import Data.Nat using (ℕ; _*_)
open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊕_; _⊗_; fin3ToTrit)
open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Algebra.LinearAlgebra.TensorRankCircuitGF3 using (sumℕ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃)
open import Sovereign.Logic.OrbitCount27 using (mk; nzB; GL3)

--------------------------------------------------------------------------------
-- 1. 可逆矩阵的枚举计数
--------------------------------------------------------------------------------

-- 对全部 3⁹ 个矩阵逐个求 φ（9 重求和，坐标按行主序）。
sumMat₃ : (Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → ℕ) → ℕ
sumMat₃ φ =
  sumℕ {3} (λ p →
  sumℕ {3} (λ q →
  sumℕ {3} (λ r →
  sumℕ {3} (λ s →
  sumℕ {3} (λ t →
  sumℕ {3} (λ u →
  sumℕ {3} (λ v →
  sumℕ {3} (λ w →
  sumℕ {3} (λ x →
    φ (fin3ToTrit p) (fin3ToTrit q) (fin3ToTrit r) (fin3ToTrit s) (fin3ToTrit t)
      (fin3ToTrit u) (fin3ToTrit v) (fin3ToTrit w) (fin3ToTrit x))))))))))

-- 可逆矩阵的个数（判据 det₃ ≠ 0，即 nzB）。
invCount : ℕ
invCount = sumMat₃ (λ a b c d e f g h i → bool→ℕ (nzB (det₃ (mk a b c d e f g h i))))

-- 内核逐项归约：3⁹ = 19,683 个矩阵里恰 11,232 个可逆。
invCount-11232 : invCount ≡ 11232
invCount-11232 = refl

-- 闭式 (3³−1)(3³−3)(3³−9) 与枚举计数相同（OrbitCount27.GL3 的定义就是那个闭式）。
invCount≡GL3 : invCount ≡ GL3
invCount≡GL3 = refl

--------------------------------------------------------------------------------
-- 2. 过 I 的全可逆平面：规范代表元的枚举计数
--------------------------------------------------------------------------------

-- a·I + b·N（N 的 9 个坐标按行主序）。
lin-IN : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Mat₃
lin-IN a b p q r s t u v w x =
  mk (a ⊕ (b ⊗ p)) (b ⊗ q) (b ⊗ r)
     (b ⊗ s) (a ⊕ (b ⊗ t)) (b ⊗ u)
     (b ⊗ v) (b ⊗ w) (a ⊕ (b ⊗ x))

-- a·I + b·N，其中 N₁₁ = 0（补空间 C 的元素，不作为参数）。
span-IN : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Mat₃
span-IN a b q r s t u v w x = lin-IN a b T₀ q r s t u v w x

-- span{I, N} 的 8 个非零元 a·I + b·N 是否全可逆，(a, b) 取遍 F₃² \ {0}。
allInv-IN : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
allInv-IN q r s t u v w x =
  (nzB (det₃ (span-IN T₁ T₀ q r s t u v w x)) ∧
   nzB (det₃ (span-IN T₁ T₁ q r s t u v w x)) ∧
   nzB (det₃ (span-IN T₁ T₂ q r s t u v w x)) ∧
   nzB (det₃ (span-IN T₂ T₀ q r s t u v w x)) ∧
   nzB (det₃ (span-IN T₂ T₁ q r s t u v w x)) ∧
   nzB (det₃ (span-IN T₂ T₂ q r s t u v w x)) ∧
   nzB (det₃ (span-IN T₀ T₁ q r s t u v w x)) ∧
   nzB (det₃ (span-IN T₀ T₂ q r s t u v w x)))

-- 一列 Trit 里首个非零分量（全零则 T₀）。
firstNonZero : List Trit → Trit
firstNonZero []       = T₀
firstNonZero (T₀ ∷ l) = firstNonZero l
firstNonZero (x ∷ l)  = x

isOne : Trit → Bool
isOne T₀ = false
isOne T₁ = true
isOne T₂ = false

-- 规范代表元判据：N₁₁ = 0（不作为参数），其余 8 个坐标里首个非零分量为 1。
canonRep : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
canonRep q r s t u v w x =
  isOne (firstNonZero (q ∷ r ∷ s ∷ t ∷ u ∷ v ∷ w ∷ x ∷ []))

-- 合取判据：规范代表元，且 span{I, N} 全可逆。
goodRep : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
goodRep q r s t u v w x =
  canonRep q r s t u v w x ∧ allInv-IN q r s t u v w x

-- 8 重求和：N₁₁ = 0 的全部 3⁸ 个矩阵里 goodRep 成立的个数。
planeRepCount : ℕ
planeRepCount =
  sumℕ {3} (λ q →
  sumℕ {3} (λ r →
  sumℕ {3} (λ s →
  sumℕ {3} (λ t →
  sumℕ {3} (λ u →
  sumℕ {3} (λ v →
  sumℕ {3} (λ w →
  sumℕ {3} (λ x →
    bool→ℕ (goodRep (fin3ToTrit q) (fin3ToTrit r) (fin3ToTrit s) (fin3ToTrit t)
                    (fin3ToTrit u) (fin3ToTrit v) (fin3ToTrit w) (fin3ToTrit x))))))))))

-- 内核逐项归约：恰 576 个。
planeRepCount-576 : planeRepCount ≡ 576
planeRepCount-576 = refl

--------------------------------------------------------------------------------
-- 3. 与台账数字的算术关系（只是算术，见头注的诚实边界）
--------------------------------------------------------------------------------

-- 11232 × 576 ≡ 8 × 808704。左边两个因子是上面的枚举计数；右边的 808704 是台账里的
-- 全可逆平面总数。从左边走到右边要用的双重计数（头注 ②③）没有进内核。
invCount·planeRepCount : invCount * planeRepCount ≡ 8 * 808704
invCount·planeRepCount = refl
