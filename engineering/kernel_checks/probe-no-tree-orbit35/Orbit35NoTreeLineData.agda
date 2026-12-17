{-# OPTIONS --rewriting --guardedness --cubical -WnoUnsupportedIndexedMatch #-}

-- | Orbit35 的直线叶子紧凑表（由 gen_no_tree_data.py 发射；不是叶子/树数据）。
-- 六个不同的一维子空间各存一个规范基向量与它正交的候选编号集合。
module Orbit35NoTreeLineData where

open import Data.Nat using (ℕ; zero; suc; _≤_)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLadermanPiecesGF3 using (vec₃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Sovereign.Base.Trit using (Trit; T₀; T₁; T₂; _⊗_)
open import Sovereign.Algebra.LinearAlgebra.GF3LaplacianN using (sumFin)
open import Sovereign.Algebra.LinearAlgebra.TensorRankIndexGF3 using (RankLE)
open import Sovereign.Algebra.LinearAlgebra.TensorRankGF3 using (Pos; Out)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLineGF3 using (line-bound≡)
open import Sovereign.Algebra.LinearAlgebra.TensorRankLeaves3Heavy35DataGF3

planeA : Fin 13 → Fin 2 → Fin 3 → Trit
planeA fzero = A₃₅ₚ0
planeA (fsuc fzero) = A₃₅ₚ1
planeA (fsuc (fsuc fzero)) = A₃₅ₚ2
planeA (fsuc (fsuc (fsuc fzero))) = A₃₅ₚ3
planeA (fsuc (fsuc (fsuc (fsuc fzero)))) = A₃₅ₚ4
planeA (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = A₃₅ₚ5
planeA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = A₃₅ₚ6
planeA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = A₃₅ₚ7
planeA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = A₃₅ₚ8
planeA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = A₃₅ₚ9
planeA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = A₃₅ₚ10
planeA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = A₃₅ₚ11
planeA (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = A₃₅ₚ12

planeHB : Fin 13 → ℕ
planeHB fzero = 9
planeHB (fsuc fzero) = 9
planeHB (fsuc (fsuc fzero)) = 10
planeHB (fsuc (fsuc (fsuc fzero))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc fzero)))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = 10
planeHB (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = 10

planeHyp : ∀ i {r} → RankLE (Fin 2) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (planeA i c k) ⊗ (T₃₅ k y z))) r → planeHB i ≤ r
planeHyp fzero = hyp₃₅ₚ0
planeHyp (fsuc fzero) = hyp₃₅ₚ1
planeHyp (fsuc (fsuc fzero)) = hyp₃₅ₚ2
planeHyp (fsuc (fsuc (fsuc fzero))) = hyp₃₅ₚ3
planeHyp (fsuc (fsuc (fsuc (fsuc fzero)))) = hyp₃₅ₚ4
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = hyp₃₅ₚ5
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) = hyp₃₅ₚ6
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) = hyp₃₅ₚ7
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) = hyp₃₅ₚ8
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) = hyp₃₅ₚ9
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) = hyp₃₅ₚ10
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) = hyp₃₅ₚ11
planeHyp (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) = hyp₃₅ₚ12

planeSel : Fin 13 → Fin 1 → Fin 13
planeSel i fzero = i

planeOrth : ∀ i s c → sumFin (λ k → (planeA i c k) ⊗ (ω₃₅ (planeSel i s) k)) ≡ T₀
planeOrth fzero fzero fzero = o₃₅ₚ0 fzero fzero (fzero , refl)
planeOrth fzero fzero (fsuc fzero) = o₃₅ₚ0 (fsuc fzero) fzero (fzero , refl)
planeOrth (fsuc fzero) fzero fzero = o₃₅ₚ1 fzero (fsuc fzero) (fzero , refl)
planeOrth (fsuc fzero) fzero (fsuc fzero) = o₃₅ₚ1 (fsuc fzero) (fsuc fzero) (fzero , refl)
planeOrth (fsuc (fsuc fzero)) fzero fzero = o₃₅ₚ2 fzero (fsuc (fsuc fzero)) (fzero , refl)
planeOrth (fsuc (fsuc fzero)) fzero (fsuc fzero) = o₃₅ₚ2 (fsuc fzero) (fsuc (fsuc fzero)) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc fzero))) fzero fzero = o₃₅ₚ3 fzero (fsuc (fsuc (fsuc fzero))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc fzero))) fzero (fsuc fzero) = o₃₅ₚ3 (fsuc fzero) (fsuc (fsuc (fsuc fzero))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc fzero)))) fzero fzero = o₃₅ₚ4 fzero (fsuc (fsuc (fsuc (fsuc fzero)))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc fzero)))) fzero (fsuc fzero) = o₃₅ₚ4 (fsuc fzero) (fsuc (fsuc (fsuc (fsuc fzero)))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero fzero = o₃₅ₚ5 fzero (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero (fsuc fzero) = o₃₅ₚ5 (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero fzero = o₃₅ₚ6 fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) fzero (fsuc fzero) = o₃₅ₚ6 (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero fzero = o₃₅ₚ7 fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) fzero (fsuc fzero) = o₃₅ₚ7 (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero fzero = o₃₅ₚ8 fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) fzero (fsuc fzero) = o₃₅ₚ8 (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero fzero = o₃₅ₚ9 fzero (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) fzero (fsuc fzero) = o₃₅ₚ9 (fsuc fzero) (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))) (fzero , refl)
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero fzero = refl
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))) fzero (fsuc fzero) = refl
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero fzero = refl
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))) fzero (fsuc fzero) = refl
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero fzero = refl
planeOrth (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))) fzero (fsuc fzero) = refl

lineA : Fin 6 → Fin 1 → Fin 3 → Trit
lineA fzero fzero = vec₃ T₁ T₁ T₀
lineA (fsuc fzero) fzero = vec₃ T₁ T₁ T₁
lineA (fsuc (fsuc fzero)) fzero = vec₃ T₁ T₁ T₂
lineA (fsuc (fsuc (fsuc fzero))) fzero = vec₃ T₁ T₂ T₀
lineA (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = vec₃ T₁ T₂ T₁
lineA (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = vec₃ T₁ T₂ T₂

lineSel : Fin 6 → Fin 4 → Fin 13
lineSel fzero fzero = (fsuc (fsuc (fsuc fzero)))
lineSel fzero (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
lineSel fzero (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
lineSel fzero (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))
lineSel (fsuc fzero) fzero = (fsuc (fsuc (fsuc fzero)))
lineSel (fsuc fzero) (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
lineSel (fsuc fzero) (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
lineSel (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
lineSel (fsuc (fsuc fzero)) fzero = (fsuc (fsuc (fsuc fzero)))
lineSel (fsuc (fsuc fzero)) (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
lineSel (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
lineSel (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
lineSel (fsuc (fsuc (fsuc fzero))) fzero = (fsuc (fsuc fzero))
lineSel (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc fzero))))
lineSel (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))
lineSel (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))))
lineSel (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = (fsuc (fsuc fzero))
lineSel (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))
lineSel (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))
lineSel (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))))))
lineSel (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = (fsuc (fsuc fzero))
lineSel (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))))
lineSel (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))
lineSel (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))))))))

lineHB : Fin 6 → ℕ
lineHB fzero = 9
lineHB (fsuc fzero) = 9
lineHB (fsuc (fsuc fzero)) = 9
lineHB (fsuc (fsuc (fsuc fzero))) = 9
lineHB (fsuc (fsuc (fsuc (fsuc fzero)))) = 9
lineHB (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = 9

lineOrth : ∀ l q → sumFin (λ k → (lineA l fzero k) ⊗ (ω₃₅ (lineSel l q) k)) ≡ T₀
lineOrth fzero fzero = refl
lineOrth fzero (fsuc fzero) = refl
lineOrth fzero (fsuc (fsuc fzero)) = refl
lineOrth fzero (fsuc (fsuc (fsuc fzero))) = refl
lineOrth (fsuc fzero) fzero = refl
lineOrth (fsuc fzero) (fsuc fzero) = refl
lineOrth (fsuc fzero) (fsuc (fsuc fzero)) = refl
lineOrth (fsuc fzero) (fsuc (fsuc (fsuc fzero))) = refl
lineOrth (fsuc (fsuc fzero)) fzero = refl
lineOrth (fsuc (fsuc fzero)) (fsuc fzero) = refl
lineOrth (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl
lineOrth (fsuc (fsuc fzero)) (fsuc (fsuc (fsuc fzero))) = refl
lineOrth (fsuc (fsuc (fsuc fzero))) fzero = refl
lineOrth (fsuc (fsuc (fsuc fzero))) (fsuc fzero) = refl
lineOrth (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc fzero)) = refl
lineOrth (fsuc (fsuc (fsuc fzero))) (fsuc (fsuc (fsuc fzero))) = refl
lineOrth (fsuc (fsuc (fsuc (fsuc fzero)))) fzero = refl
lineOrth (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc fzero) = refl
lineOrth (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc fzero)) = refl
lineOrth (fsuc (fsuc (fsuc (fsuc fzero)))) (fsuc (fsuc (fsuc fzero))) = refl
lineOrth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) fzero = refl
lineOrth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc fzero) = refl
lineOrth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc fzero)) = refl
lineOrth (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) (fsuc (fsuc (fsuc fzero))) = refl

lineHyp : ∀ l {r} → RankLE (Fin 1) (Pos 3) (Out 3) (λ c y z → sumFin (λ k → (lineA l c k) ⊗ (T₃₅ k y z))) r → lineHB l ≤ r
lineHyp fzero = line-bound≡ B₃₅ (lineA fzero) 9 refl
lineHyp (fsuc fzero) = line-bound≡ B₃₅ (lineA (fsuc fzero)) 9 refl
lineHyp (fsuc (fsuc fzero)) = line-bound≡ B₃₅ (lineA (fsuc (fsuc fzero))) 9 refl
lineHyp (fsuc (fsuc (fsuc fzero))) = line-bound≡ B₃₅ (lineA (fsuc (fsuc (fsuc fzero)))) 9 refl
lineHyp (fsuc (fsuc (fsuc (fsuc fzero)))) = line-bound≡ B₃₅ (lineA (fsuc (fsuc (fsuc (fsuc fzero))))) 9 refl
lineHyp (fsuc (fsuc (fsuc (fsuc (fsuc fzero))))) = line-bound≡ B₃₅ (lineA (fsuc (fsuc (fsuc (fsuc (fsuc fzero)))))) 9 refl

