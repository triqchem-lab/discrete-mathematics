{-# OPTIONS --rewriting --guardedness --cubical #-}
-- 负对照: 第一版的搬运公式（第三因子按 E_k′k 读, β 取「左乘」的矩阵）在轨道 23 的块 4 上不成立。
-- 数值: 这一点旧公式给 1, 应为 0。内核必须拒绝。
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Product using (proj₁; proj₂; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Sovereign.Base.Trit using (Trit; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3Dim using (δc)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.Matrix3DetGF3 using (Mat₃)
open import Sovereign.Algebra.LinearAlgebra.Matrix3HyperplaneGF3 using (SL)
open import Sovereign.Algebra.LinearAlgebra.TensorRankTransportGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3TreeGF3
open import Sovereign.Algebra.LinearAlgebra.TensorRankPlaneFlatGF3 using (B₇)

-- 第一版的表
βL : Mat₃ → Fin 9 → Fin 9 → Trit
βL L j j′ = (δc (proj₁ (unpos₉ j)) (proj₁ (unpos₉ j′))) ⊗ (L (proj₂ (unpos₉ j)) (proj₂ (unpos₉ j′)))

wrong : (SL (B₇ fzero) (fzero , fzero) ((fsuc fzero) , fzero)) ≡
        sumFin (λ i → (αR R̂₂₃ₚ4 (pos₉ (fzero , fzero)) i) ⊗ sumFin (λ j → (βL L̂₂₃ₚ4 (pos₉ ((fsuc fzero) , fzero)) j) ⊗ SL (C₂₃ₚ4 fzero) (unpos₉ i) (unpos₉ j)))
wrong = refl
