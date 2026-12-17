{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegF27SpanInvZero where

open import Data.Fin using (Fin)
open import Data.Product using (_×_; _,_; Σ)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (T₀; T₁)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃; I₃)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3 using (mm₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3F27GF3 using (N₃; N²₃)
open import Sovereign.Logic.F27Copies using (span-par; F27-members)
open import Sovereign.Logic.F27Span using (F27-members; F27-member-∈)

-- 错误的断言（命题层）：零矩阵在 M40 那一份里也有逆。
-- 真相是 F27Span.F27-invᵖ 的左支：零矩阵走「恒为 T₀」那一支，没有逆。
-- mm₃ 0 M′ 的 (0, 0) 位是 T₀，I₃ 的 (0, 0) 位是 T₁ → 必须报否。
wrong-inv-zero :
  Σ Mat₃ (λ M′ → (M′ ∈ F27-members) × (∀ i j → (mm₃ (λ _ _ → T₀) M′) i j ≡ I₃ i j))
wrong-inv-zero = span-par N₃ N²₃ (T₁ , T₀ , T₀) , F27-member-∈ T₁ T₀ T₀ , λ i j → refl
