{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Sovereign.Logic.NrmCount27
-- 归一化的可逆矩阵的枚举计数：3⁹ = 19,683 个矩阵里恰 5,616 个「可逆，且 9 个坐标里首个非零分量为 1」。
--
-- 数学背景：GF(3) 上的可逆 3×3 矩阵共 11,232 个（MatrixEnum27.invCount-11232）。把每个矩阵的 9 个坐标
--   同乘一个非零常数，得到的矩阵左乘出的平面不变（PlaneOrbits27.samePlane-act-scale）；
--   「归一化」是在每个这样的纯量陪集 {Y , 2·Y} 里取一个的判据。
--   计数路线 (k, Y) ∈ Fin 144 × Nrm ↦ Y·span{I, repOf k} 里，Nrm 就是归一化的可逆矩阵。
--   Python 全枚举读数见 engineering/kernel_checks/probe-27-bridge/orbits_inj.py：归一化可逆矩阵 5,616 个，
--   每个纯量陪集里恰一个。
--
-- 本模块证明的定理：
--   ★ nrmCount-5616      nrmCount ≡ 5616（内核对 3⁹ 个矩阵逐项归约）
--   ★ nrmCount·2         nrmCount * 2 ≡ invCount
--   ★ copies·nrmCount    copies * nrmCount ≡ 808704
--   ★ nrmInv?-coords     坐标判据作用在 M 的 9 个坐标上，就是「可逆 ∧ nrm? M」——
--                        与 PlaneOrbits27 里单射性定理用的谓词 nrm? 是同一个
--
-- 诚实边界：nrmCount·2 与 copies·nrmCount 只是算术（内核把两边归约成数字）。
--   「每个纯量陪集里恰一个归一化」「(k, Y) 给出的平面两两不同且取遍全部好平面」都不在本模块：
--   前者只有 Python 读数；后者已在别的模块做完（2026-12-17）——单射 Logic.PlaneOrbits27.orbit-inj、
--   满射 Logic.PlaneSurj27.orbit-surj、合成的双射 Logic.PlaneBij27.canon-plane-bij，
--   计数定理是 Logic.PlaneBij27.canon-count（数的是规范坐标，靠双射读成平面的个数）。
--   所以 copies·nrmCount 本身仍然只是算术。
--
-- 复用（不重写）：MatrixEnum27 的 sumMat₃ / firstNonZero / isOne / invCount、OrbitCount27 的 mk / nzB、
--   F27Copies 的 copies、PlaneOrbits27 的 nrm?。

module Sovereign.Logic.NrmCount27 where

open import Data.Nat using (ℕ; _*_)
open import Data.Bool using (Bool; true; _∧_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂)
open import Sovereign.Synthesis.NumberTheory.HammingMetric using (bool→ℕ)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; det₃)
open import Sovereign.Logic.OrbitCount27 using (mk; nzB)
open import Sovereign.Logic.MatrixEnum27 using (sumMat₃; firstNonZero; isOne; invCount)
open import Sovereign.Logic.F27Copies using (copies)
open import Sovereign.Logic.PlaneOrbits27 using (nrm?)

--------------------------------------------------------------------------------
-- 1. 坐标判据
--------------------------------------------------------------------------------

-- 9 个坐标，按行读
coordsᶜ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → List Trit
coordsᶜ a b c d e f g h i = a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ []

-- 归一化：9 个坐标里首个非零分量为 1（零矩阵不算）
nrm?ᶜ : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
nrm?ᶜ a b c d e f g h i = isOne (firstNonZero (coordsᶜ a b c d e f g h i))

-- 归一化可逆（坐标判据）
nrmInv? : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Bool
nrmInv? a b c d e f g h i = (nzB (det₃ (mk a b c d e f g h i))) ∧ nrm?ᶜ a b c d e f g h i

-- ★ 坐标判据作用在 M 的 9 个坐标上，就是矩阵写法的「可逆 ∧ 归一化」
--   （det₃ 与 PlaneOrbits27.coords₉ 都是按 9 个坐标读的，定义展开即得）
nrmInv?-coords : ∀ (M : Mat₃) →
                 nrmInv? (M fzero fzero) (M fzero (fsuc fzero)) (M fzero (fsuc (fsuc fzero)))
                         (M (fsuc fzero) fzero) (M (fsuc fzero) (fsuc fzero)) (M (fsuc fzero) (fsuc (fsuc fzero)))
                         (M (fsuc (fsuc fzero)) fzero) (M (fsuc (fsuc fzero)) (fsuc fzero))
                         (M (fsuc (fsuc fzero)) (fsuc (fsuc fzero))) ≡
                 (nzB (det₃ M)) ∧ nrm? M
nrmInv?-coords M = refl

-- 坐标写法的版本：作用在 mk 的 9 个坐标上
nrm?ᶜ-mk : ∀ a b c d e f g h i → nrm?ᶜ a b c d e f g h i ≡ nrm? (mk a b c d e f g h i)
nrm?ᶜ-mk a b c d e f g h i = refl

--------------------------------------------------------------------------------
-- 2. 计数
--------------------------------------------------------------------------------

-- 3⁹ 个矩阵里归一化可逆的个数
nrmCount : ℕ
nrmCount = sumMat₃ (λ a b c d e f g h i → bool→ℕ (nrmInv? a b c d e f g h i))

-- ★ 内核逐项归约：恰 5,616 个
nrmCount-5616 : nrmCount ≡ 5616
nrmCount-5616 = refl

-- 2 × 5,616 = 11,232 = invCount（只是算术；「每个纯量陪集里恰一个」本模块没证）
nrmCount·2 : nrmCount * 2 ≡ invCount
nrmCount·2 = refl

-- 144 × 5,616 = 808,704（只是算术，不是好平面的计数定理——见头注的诚实边界）
copies·nrmCount : copies * nrmCount ≡ 808704
copies·nrmCount = refl
