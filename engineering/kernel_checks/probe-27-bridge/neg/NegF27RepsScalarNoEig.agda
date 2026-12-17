{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27RepsScalarNoEig where

open import Data.Bool using (Bool; true)
open import Data.Product using (_,_)
open import Data.Fin using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₀)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Logic.OrbitCount27 using (noEig)
open import Sovereign.Logic.F27Gen using (genN; genN²; nonscalar-no-eig)
open import Sovereign.Logic.F27Copies using (span-par; no-eigᵐ)
open import Sovereign.Logic.F27Reps using (ns∈)

-- 错误的断言：一份里的纯量成员（参数 (x , 0 , 0)）也无特征值。
-- 真相：纯量成员都有特征值（F27Gen 的 scalar-eig-all）；ns∈ 要的前提 not (scalar? (x , T₀ , T₀)) ≡ true
--       被内核算成 false ≡ true → 必须报否。
wrong-scalar-no-eig : ∀ a b c d e f g h i → noEig a b c d e f g h i ≡ true → ∀ x →
                      no-eigᵐ (span-par (genN a b c d e f g h i) (genN² a b c d e f g h i) (x , T₀ , T₀)) ≡ true
wrong-scalar-no-eig a b c d e f g h i nxe x =
  nonscalar-no-eig a b c d e f g h i nxe (x , T₀ , T₀) (ns∈ (x , T₀ , T₀) refl)
