{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 探针（预期通过，exit=0）：对全部 3⁹ = 19,683 个矩阵各算一次平方并比较，由内核判定全部成立——只量成本。
-- 每个矩阵算两遍 mm₃（内核归约不共享求值），所以这是「19,683 个矩阵各算一次 mm₃ 再比较」的上界读数；
-- 「伴随矩阵给逆：对全部矩阵验证 mm₃ M (adj M) ≡ (det M) · I₃」那一步的成本可以拿它估。
-- 运行：agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval engineering/kernel_checks/probe-27-bridge/kernel-eval/MmEnumCost.agda   # 2026-12-16：8 秒（含约 3 秒依赖加载）；每个矩阵算了两遍 mm₃，是「各算一遍再比较」的上界
module MmEnumCost where

open import Data.Bool using (Bool; true)
open import Relation.Nullary using (Dec)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.F27Copies using (mat≡ᵇ; decAllTrit⁹)

SqP : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set
SqP a b c d e f g h i =
  mat≡ᵇ (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i))
        (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i)) ≡ true

sqP? : ∀ a b c d e f g h i → Dec (SqP a b c d e f g h i)
sqP? a b c d e f g h i = decBoolEq (mat≡ᵇ (mm₃ M M) (mm₃ M M)) true
  where
  M : Mat₃
  M = mk a b c d e f g h i

-- 内核必须把 19,683 个判定全部算完才能接受这里的 refl
sq-all : ∀ a b c d e f g h i → SqP a b c d e f g h i
sq-all = isYes-holds (decAllTrit⁹ SqP sqP?) refl
