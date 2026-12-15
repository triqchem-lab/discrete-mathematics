{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}
module NegEigWrongN11 where
open import Data.Bool using (Bool)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Nullary using (Dec)
open import Relation.Nullary.Decidable.Core using (isYes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; T₁)
open import Sovereign.Logic.Relation27 using (decBoolEq; isYes-holds)
open import Sovereign.Logic.OrbitCount27 using (noEig)
open import Sovereign.Logic.MatrixEnum27 using (allInv-IN)
open import Sovereign.Logic.PlaneEig27 using (decAllTrit⁸)
-- 错误的全称命题：把补空间条件 N₁₁ = 0 写成 N₁₁ = 1（有反例），3⁸ 检查必须报否
wrong-agree : ∀ (q r s t u v w x : Trit) → allInv-IN q r s t u v w x ≡ noEig T₁ q r s t u v w x
wrong-agree =
  isYes-holds
    (decAllTrit⁸ (λ q r s t u v w x → allInv-IN q r s t u v w x ≡ noEig T₁ q r s t u v w x)
                (λ q r s t u v w x → decBoolEq (allInv-IN q r s t u v w x)
                                                (noEig T₁ q r s t u v w x)))
    refl
