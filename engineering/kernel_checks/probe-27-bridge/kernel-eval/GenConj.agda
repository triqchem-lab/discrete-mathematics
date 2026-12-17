{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
-- 探针（不进库）：第①步 ok-gen 的第 3 个合取项，用 span-rep 显式写成单独的 Bool 定理并全枚举，量时间。
-- ok-gen N N² ≡ true 本身读不出合取项（同目录 ShapeOkGen.agda）；这里绕开它。
-- 运行：agda --no-write-interfaces -i src -i engineering/kernel_checks/probe-27-bridge/kernel-eval \
--         engineering/kernel_checks/probe-27-bridge/kernel-eval/GenConj.agda
-- 2026-12-16：exit=0，29 秒（含约 3 秒的依赖加载）。
module GenConj where

open import Data.Bool using (Bool; true)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable.Core using (_→?_)
open import Sovereign.Base.Trit using (Trit)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Logic.OrbitCount27 using (mk; noEig)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.F27Copies using (span-rep; in-span?; decAllTrit⁹)

-- N 落在 S(rep N) 里（ok-gen 的第 3 个合取项，rep N = span-rep N N²）
Conj3 : Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Trit → Set
Conj3 a b c d e f g h i =
  noEig a b c d e f g h i ≡ true →
  in-span? (span-rep (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i)))
           (mm₃ (span-rep (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i)))
                (span-rep (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i))))
           (mk a b c d e f g h i) ≡ true

conj3? : ∀ a b c d e f g h i → Dec (Conj3 a b c d e f g h i)
conj3? a b c d e f g h i =
  decBoolEq (noEig a b c d e f g h i) true →?
  decBoolEq (in-span? (span-rep (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i)))
                      (mm₃ (span-rep (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i)))
                           (span-rep (mk a b c d e f g h i) (mm₃ (mk a b c d e f g h i) (mk a b c d e f g h i))))
                      (mk a b c d e f g h i))
            true

-- 全枚举：3⁹ 个矩阵
conj3-all : ∀ a b c d e f g h i → Conj3 a b c d e f g h i
conj3-all = isYes-holds (decAllTrit⁹ Conj3 conj3?) refl
