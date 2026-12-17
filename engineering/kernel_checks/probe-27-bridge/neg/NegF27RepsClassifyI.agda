{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27RepsClassifyI where

open import Data.Fin using (Fin)
open import Data.Product using (Σ; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.F27Gen using (genN; genN²)
open import Sovereign.Logic.F27Span using (InSpan)
open import Sovereign.Logic.F27Reps using (repOf; repOf²; copies-classify)

-- 错误的断言：把「每个 S(N) 都是表里的某一份」用到 N = I₃ 上。
-- 真相：I₃ 有特征值，内核算出 noEig（I₃ 的 9 个分量）为 false，前提里的 refl 是 false ≡ true → 必须报否。
--       （S(I₃) 只有 3 个纯量成员，表里每一份都有 27 个成员，所以结论对每个下标都不成立；
--         这一句是数学事实，内核在这里拒绝的理由只是前提付不出来。）
wrong-classify-I : Σ (Fin 144) λ k → ∀ M →
                   (InSpan (genN T₁ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁) (genN² T₁ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁) M →
                    InSpan (repOf k) (repOf² k) M) ×
                   (InSpan (repOf k) (repOf² k) M →
                    InSpan (genN T₁ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁) (genN² T₁ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁) M)
wrong-classify-I = copies-classify T₁ T₀ T₀ T₀ T₁ T₀ T₀ T₀ T₁ refl
