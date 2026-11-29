{-# OPTIONS --rewriting --guardedness --cubical #-}
-- 正对照: 同一点上修正后的公式（βT）成立。
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (_,_)
open import Sovereign.Base.Trit using (Trit; T₀; _⊗_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇)

right : (SL (B₇ fzero) (fzero , fzero) ((fsuc fzero) , fzero)) ≡
        sumFin (λ i → (αR R̂₂₃ₚ4 (pos₉ (fzero , fzero)) i) ⊗ sumFin (λ j → (βT L̂₂₃ₚ4 (pos₉ ((fsuc fzero) , fzero)) j) ⊗ SL (C₂₃ₚ4 fzero) (unpos₉ i) (unpos₉ j)))
right = refl
